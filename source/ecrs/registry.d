/// Global runtime registry for component types.
/// Assigns each component type a stable numeric `ComponentId` and stores its name, byte size, and lifecycle/serialization hooks so dynamic callers (such as Datalog, scripting, and serialization) can work with components by id or name.
///
/// All lookups and registrations are thread-safe; concurrent first-time calls to `componentId!T` safely agree on a single id.
/// `free` is the only non-thread-safe operation and should only be called during shutdown after all contexts are freed.
module ecrs.registry;

static import bc.monitor;
import bc.monitor : write;
static import core.atomic;
public import ecrs.hooks;
static import fp.algorithms;
static import fp.dynarray;
import fp.dynarray : growToSize, size, slice;
static import fp.hashtable;
static import fp.pointer;
static import fp.string;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// A component type's id: its index in the registry's tables and in a `Context`'s storage table.
alias ComponentId = size_t;

/// A `ComponentId` narrowed to 32 bits, for records stored many times over.
alias CompactComponentId = uint;


// --- registration and lookup -------------------------------------------------

/// Allocates the next unused `ComponentId` for manual registration with `registerType`.
/// Ids start at 0 and increment sequentially until `free` resets the registry.
///
/// Returns: Next monotonically increasing component id.
///
/// Examples:
/// ---
/// immutable first = freshId();
/// assert(freshId() == first + 1);
/// ---
ComponentId freshId() {
	immutable id = core.atomic.atomicOp!"+="(activeState.idCounter, 1) - 1;

	assert(id < fp.pointer.allocationRefused, "component ids exhausted");
	return id;
}

// wrapper: takes the registry lock around the locked registration
/// Manually registers a component named `name` under `componentId` (typically from `freshId`) with the given byte size and hooks.
/// Each name may only be registered once.
///
/// Returns `componentId` on success, or `fp.pointer.notFound` if allocation fails (leaving the registry unchanged).
///
/// Params:
///   name = Unique non-empty component name.
///   componentId = Registered component type identifier.
///   typeSize = Size in bytes of one component value.
///   hooks = Lifecycle, remap, and serialization hooks for the component.
///
/// Returns: Registered `componentId`, or `fp.pointer.notFound` if allocation failed.
///
/// Examples:
/// ---
/// immutable id = registerType("RegisterTypeExample", freshId(), 8);
/// assert(id != fp.pointer.notFound);
/// assert(idOf("RegisterTypeExample") == id);
/// assert(elementSizeOf(id) == 8);
/// ---
ComponentId registerType(const(char)[] name, ComponentId componentId, size_t typeSize, Hooks hooks = Hooks.init) @trusted {
	return registerTypeLocked(activeState.registry.write.value, name, componentId, typeSize, hooks);
}

/// Compile-time registry name for component `(T, unique)`: `T`'s fully qualified name, with `#unique` appended when `unique != 0`.
/// Using the fully qualified name keeps identically named types from different modules distinct.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// static assert(componentName!int == "int");
/// static assert(componentName!(int, 12) == "int#12");
/// ---
template componentName(T, size_t unique = 0) {
	static if (unique == 0) enum componentName = __traits(fullyQualifiedName, T);
	else enum componentName = __traits(fullyQualifiedName, T) ~ "#" ~ decimal!unique;
}

/// Returns the `ComponentId` for `(T, unique)`, automatically registering `T`'s name, size, and hooks on first use.
/// Pass a nonzero `unique` value to register the same underlying type as a separate component.
///
/// Returns `fp.pointer.notFound` if registration fails; a subsequent call will retry.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Returns: Component id for `(T, unique)`, or `fp.pointer.notFound` if registration failed.
///
/// Examples:
/// ---
/// static struct Size { float width, height; }
/// immutable id = componentId!Size();
/// assert(id != fp.pointer.notFound);
/// assert(componentId!Size() == id);
/// assert(componentId!(Size, 1)() != id);
/// ---
ComponentId componentId(T, size_t unique = 0)() @trusted {
	static shared ComponentId id = fp.pointer.notFound;
	static shared size_t cachedEpoch = 0;
	static shared size_t cachedAttachment = 0;
	auto state = activeState;
	immutable currentAttachment = core.atomic.atomicLoad!(core.atomic.MemoryOrder.acq)(attachEpoch);
	if (core.atomic.atomicLoad!(core.atomic.MemoryOrder.acq)(cachedAttachment) == currentAttachment
		&& core.atomic.atomicLoad!(core.atomic.MemoryOrder.acq)(cachedEpoch) == core.atomic.atomicLoad!(core.atomic.MemoryOrder.acq)(state.epoch))
		return core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(id);
	return registerComponentId!(T, unique)(state, currentAttachment, id, cachedEpoch, cachedAttachment);
}

/// Eagerly registers each component type in `Ts` (useful before deserializing a context).
/// Returns `false` if any registration fails, while still attempting the remaining types.
///
/// Params:
///   Ts = Component types to register.
///
/// Returns: True if every type registered successfully, or false if any failed.
///
/// Examples:
/// ---
/// static struct Health { int points; }
/// assert(register!(Health, float)());
/// assert(idOf(componentName!Health.ptr) == componentId!Health());
/// ---
bool register(Ts...)() {
	bool registered = true;
	static foreach (T; Ts)
		registered &= componentId!T() != fp.pointer.notFound;
	return registered;
}

/// The id registered under `name`, or `fp.pointer.notFound` if there is none.
///
/// Params:
///   name = Component name to look up.
///
/// Returns: Registered component id, or `fp.pointer.notFound` if unknown.
///
/// Examples:
/// ---
/// immutable id = componentId!long();
/// assert(idOf("long") == id);
/// assert(idOf("LookupComponentIdMissing") == fp.pointer.notFound);
/// ---
ComponentId idOf(S)(S name) @trusted if (fp.string.isStringLike!S) {
	static if (is(S : const(char)[])) auto nameSlice = name;
	else auto nameSlice = fp.string.sliceTerminated(name);
	auto tables = bc.monitor.read(activeState.registry);
	auto found = fp.hashtable.find(ByName(tables.value.records.slice), tables.value.byName, nameSlice);

	assert(found is null || *found < tables.value.records.size, "name index points past records");
	return found is null ? fp.pointer.notFound : *found;
}

/// The size in bytes registered for `componentId`, or `fp.pointer.notFound` for an unknown id.
///
/// Params:
///   componentId = Registered component type identifier.
///
/// Returns: Registered element size in bytes, or `fp.pointer.notFound` if unknown.
///
/// Examples:
/// ---
/// assert(elementSizeOf(componentId!short()) == short.sizeof);
/// assert(elementSizeOf(fp.pointer.notFound) == fp.pointer.notFound);
/// ---
size_t elementSizeOf(ComponentId componentId) @trusted {
	auto tables = bc.monitor.read(activeState.registry);
	if (componentId >= tables.value.records.size) return fp.pointer.notFound;

	assert(tables.value.records[componentId].name.ptr !is null || tables.value.records[componentId].size == fp.pointer.notFound, "size recorded for unregistered id");
	return tables.value.records[componentId].size;
}

/// The hooks registered for `componentId`, or `Hooks.init`, no hooks, for an unknown id.
///
/// Params:
///   componentId = Registered component type identifier.
///
/// Returns: Registered `Hooks` for `componentId`, or `Hooks.init` if unknown.
///
/// Examples:
/// ---
/// assert(hooksOf(componentId!ubyte()) == Hooks.init);
/// assert(hooksOf(fp.pointer.notFound) == Hooks.init);
/// ---
Hooks hooksOf(ComponentId componentId) @trusted {
	auto tables = bc.monitor.read(activeState.registry);
	if (componentId >= tables.value.records.size) return Hooks.init;

	assert((tables.value.records[componentId].hooks.serializeFunction is null) == (tables.value.records[componentId].hooks.deserializeFunction is null), "asymmetric serialization hooks");
	return tables.value.records[componentId].hooks;
}

/// Updates the `RelationTrait` flags (such as `symmetric` or `transitive`) on the registered binary relation `componentId`.
/// Also increments `traitsGeneration` so Datalog programs know to recompute affected strata.
///
/// Params:
///   componentId = Registered component type identifier.
///   traits = Bitmask of `RelationTrait` flags for the binary relation.
///
/// Examples:
/// ---
/// static struct Above { enum bool isDynamic = false, holdsTerms = false; EntityId[1] related; }
/// immutable id = componentId!Above();
/// setRelationTraits(id, RelationTrait.transitive);
/// assert(hooksOf(id).shape.traits == RelationTrait.transitive);
/// setRelationTraits(id, 0);
/// ---
void setRelationTraits(ComponentId componentId, uint traits) @trusted {
	with (activeState.registry.write) {
		auto records = value.records.slice;
		assert(componentId < records.length, "traits on id past records");
		assert(records[componentId].name.ptr !is null, "traits on unregistered component");
		assert(traits <= ubyte.max, "relation traits out of range");
		assert(traits == 0 || records[componentId].hooks.shape.columns == 1, "traits need a binary relation");
		records[componentId].hooks.shape.traits = cast(ubyte) traits;
		assert(validateTables(value), "registry invariants violated after setting traits");
	}
	core.atomic.atomicOp!"+="(activeState.traitChanges, 1);
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Binary relation component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// static struct Below { enum bool isDynamic = false, holdsTerms = false; EntityId[1] related; }
/// setRelationTraits!Below(RelationTrait.symmetric);
/// assert(hooksOf(componentId!Below()).shape.traits == RelationTrait.symmetric);
/// setRelationTraits!Below(0);
/// ---
template setRelationTraits(T, size_t unique = 0) {
	void setRelationTraits(uint traits) {
		immutable id = componentId!(T, unique)();
		assert(id != fp.pointer.notFound, "traits on component that could not register");
		.setRelationTraits(id, traits);
	}
}

// wrapper: reads a private counter
/// A counter every `setRelationTraits` advances.
///
/// Returns: Current trait change counter incremented by `setRelationTraits`.
///
/// Examples:
/// ---
/// static struct Near { enum bool isDynamic = false, holdsTerms = false; EntityId[1] related; }
/// immutable before = traitsGeneration();
/// setRelationTraits(componentId!Near(), 0);
/// assert(traitsGeneration() == before + 1);
/// ---
size_t traitsGeneration() { return core.atomic.atomicLoad(activeState.traitChanges); }

/// The name registered for `componentId`, which lives until `free`, or null for an unknown id.
///
/// Params:
///   componentId = Registered component type identifier.
///
/// Returns: Null-terminated registered name for `componentId`, or null if unknown.
///
/// Examples:
/// ---
/// assert(fp.string.equal(nameOf(componentId!byte()), "byte"));
/// assert(nameOf(fp.pointer.notFound) is null);
/// ---
const(char)* nameOf(ComponentId componentId) @trusted {
	auto tables = bc.monitor.read(activeState.registry);
	if (componentId >= tables.value.records.size) return null;
	const name = tables.value.records[componentId].name.ptr;

	assert(name is null || fp.string.size(tables.value.records[componentId].name) > 0, "registered component has empty name");
	return name;
}

/// Whether the registry's tables satisfy every invariant: the name index and record table agree on every registered id, unregistered gaps are empty, and hooks are well-formed.
///
/// Returns: True if all registry table, name-index, and hook invariants hold.
///
/// Examples:
/// ---
/// immutable id = componentId!int();
/// assert(id != fp.pointer.notFound);
/// assert(validateInvariants());
/// ---
bool validateInvariants() @trusted {
	auto tables = bc.monitor.read(activeState.registry);
	return validateTables(tables.value);
}

// wrapper: exposes the active registry state handle for shared-library plugins
/// Returns an opaque handle to the active global registry so dynamically loaded libraries can share one registry via `attachRegistry`.
///
/// Returns: Non-null opaque handle to the active component registry.
///
/// Examples:
/// ---
/// assert(registryHandle() !is null);
/// ---
void* registryHandle() @trusted { return activeState; }

/// Attaches this binary's component registry to the host registry identified by `handle` (from `registryHandle`), or restores the local default when `handle` is null.
/// Call during plugin initialization before querying host contexts so every `ComponentId` agrees across shared-library boundaries.
/// Must not be called while other threads are accessing the registry.
///
/// Params:
///   handle = Opaque handle returned by `registryHandle`, or null to restore the local default registry.
///
/// Examples:
/// ---
/// void* handle = registryHandle();
/// attachRegistry(handle);
/// assert(registryHandle() is handle);
/// ---
void attachRegistry(void* handle) @trusted {
	auto target = handle is null ? &defaultState : cast(RegistryState*) handle;
	if (target is activeState) return;
	activeState = target;
	core.atomic.atomicOp!"+="(attachEpoch, 1);
}

/// Releases all memory held by the global registry and resets it to an empty state (useful for clean shutdown under leak checkers).
/// Free all `Context` instances before calling this, because their storages are indexed by the component ids already issued.
/// Must not be called while other threads are accessing the registry.
///
/// Examples:
/// ---
/// immutable before = componentId!dchar();
/// free();
/// assert(elementSizeOf(before) == fp.pointer.notFound);
/// assert(componentId!dchar() == 0);
/// ---
void free() @trusted {
	auto tables = activeState.registry.write;
	assert(validateTables(tables.value), "registry invariants violated before free");

	fp.hashtable.free(tables.value.byName);
	fp.dynarray.free(tables.value.records);
	core.atomic.atomicStore(activeState.idCounter, 0);
	core.atomic.atomicOp!"+="(activeState.epoch, 1);

	assert(tables.value.byName.isNull, "name index not freed");
	assert(tables.value.records.isNull, "records not freed");
	assert(validateTables(tables.value), "freed registry violates invariants");
}


// --- helpers -----------------------------------------------------------------

private ComponentId registerComponentId(T, size_t unique)(
	RegistryState* state,
	size_t currentAttachment,
	ref shared ComponentId id,
	ref shared size_t cachedEpoch,
	ref shared size_t cachedAttachment,
) @trusted {
	pragma(inline, false);
	auto tables = state.registry.write;
	immutable current = core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(state.epoch);
	if (core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(cachedAttachment) != currentAttachment
		|| core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(cachedEpoch) != current) {
		immutable name = componentName!(T, unique);
		ComponentId registered = fp.pointer.notFound;
		if (!tables.value.byName.isNull) {
			const existing = fp.hashtable.find(ByName(tables.value.records.slice), tables.value.byName, name);
			if (existing !is null) {
				assert(tables.value.records[*existing].size == T.sizeof, "component name already registered with different size");
				registered = *existing;
			}
		}
		if (registered == fp.pointer.notFound)
			registered = registerTypeLocked(tables.value, name, freshId(), T.sizeof, hooksFor!T());
		if (registered == fp.pointer.notFound) return fp.pointer.notFound;
		assert(registered < tables.value.records.size, "registered id has no record");
		core.atomic.atomicStore!(core.atomic.MemoryOrder.raw)(id, registered);
		core.atomic.atomicStore!(core.atomic.MemoryOrder.rel)(cachedEpoch, current);
		core.atomic.atomicStore!(core.atomic.MemoryOrder.rel)(cachedAttachment, currentAttachment);
	}
	immutable result = core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(id);

	assert(result < tables.value.records.size, "cached id past records");
	return result;
}

// What the registry holds for one component id; a null `name` means the id was never registered.
private struct Registered {
	fp.string.String name;
	size_t size = fp.pointer.notFound;
	Hooks hooks;
}

// The `fp.hashtable` view of the name index, whose slots are component ids looked up by their registered names.
private struct ByName {
	alias Slot = ComponentId;
	alias Key = const(char)[];
	const(Registered)[] records;

	const(char)[] keyOf(ref const ComponentId id) const @nogc nothrow @trusted {
		assert(id < records.length, "name index slot past records");
		assert(records[id].name.ptr !is null, "name index slot naming no registered component");

		return fp.string.slice(records[id].name);
	}
	size_t hash(const(char)[] key) const @nogc nothrow { return cast(size_t) fp.algorithms.hashShortBytes(key); }
	bool equal(const(char)[] left, const(char)[] right) const @nogc nothrow { return left == right; }
}

// Behind a spinlock rather than `bc.mutex`, which `create` allocates and so would itself need a race-free lazy initialization.
private struct RegistryState {
	bc.monitor.Monitor!Tables registry;
	shared ComponentId idCounter = 0;
	// Bumped by `free` so every id `componentId` cached is registered afresh; starting at 1 means a fresh cache never matches.
	shared size_t epoch = 1;
	shared size_t traitChanges = 0;
}

private __gshared RegistryState defaultState;
private __gshared RegistryState* activeState = &defaultState;
// Bumped by `attachRegistry` so every cached `componentId` re-resolves against the newly attached registry.
private shared size_t attachEpoch = 1;

// fp.hashtable and fp.dynarray may reallocate on growth, so these fields, never local copies, must be what every insert is handed.
private struct Tables {
	fp.hashtable.HashTable!ComponentId byName; // the ids of `records` that hold a name, an `fp.hashtable` through `ByName`
	fp.dynarray.DynamicArray!Registered records; // dynarray indexed by component id
}

// Lookups treat a table that does not exist yet as empty, so the tables are created on first registration.
private bool reserve(ref Tables tables, ComponentId componentId) @trusted {
	assert(componentId < fp.pointer.allocationRefused, "component id is a sentinel");

	if (tables.byName.isNull) tables.byName = fp.hashtable.create!ComponentId();
	if (tables.byName.isNull) return false;
	assert(fp.hashtable.valid(tables.byName), "registry name index is not a table");
	immutable oldSize = tables.records.size;
	if (oldSize > componentId) return true;
	if (tables.records.growToSize(componentId + 1) is null) return false;
	foreach (i; oldSize .. componentId + 1) tables.records[i] = Registered.init;

	assert(tables.records.size == componentId + 1, "registry grown to wrong size");
	return true;
}

private bool validateTables(const ref Tables tables) @trusted {
	if (tables.byName.isNull) return tables.records.size == 0;
	bool ok = fp.hashtable.validateInvariants(ByName(tables.records.slice), tables.byName)
		&& fp.dynarray.validateInvariants(tables.records);
	size_t registered = 0;
	foreach (id; 0 .. tables.records.size) {
		const rec = &tables.records[id];
		if (rec.name.ptr is null) {
			ok = ok && rec.size == fp.pointer.notFound && rec.hooks == Hooks.init;
		} else {
			++registered;
			const found = fp.hashtable.find(ByName(tables.records.slice), tables.byName, fp.string.slice(rec.name));
			ok = ok && fp.string.size(rec.name) > 0 && found !is null && *found == id;
			ok = ok && (rec.hooks.serializeFunction is null) == (rec.hooks.deserializeFunction is null);
			ok = ok && (rec.hooks.shape.traits == 0 || rec.hooks.shape.columns == 1);
		}
	}
	size_t indexed = 0;
	foreach (id; fp.hashtable.occupied(tables.byName)) {
		++indexed;
		ok = ok && *id < tables.records.size && tables.records[*id].name.ptr !is null;
	}
	return ok && registered == indexed;
}

private ComponentId registerTypeLocked(ref Tables tables, const(char)[] name, ComponentId componentId, size_t typeSize, Hooks hooks) @trusted {
	assert(name.length > 0, "component with no name");
	assert(componentId < fp.pointer.allocationRefused, "component id is a sentinel");
	assert((hooks.serializeFunction is null) == (hooks.deserializeFunction is null), "asymmetric serialization hooks");
	assert(hooks.shape.traits == 0 || hooks.shape.columns == 1, "traits need a binary relation");
	assert(validateTables(tables), "registry invariants violated before registration");

	if (!reserve(tables, componentId)) return fp.pointer.notFound;
	assert(tables.records[componentId].name.ptr is null, "component id registered twice");
	assert(fp.hashtable.find(ByName(tables.records.slice), tables.byName, name) is null, "component name registered twice");
	auto cloned = fp.string.clone(name);
	if (cloned.isNull) return fp.pointer.notFound;
	// The record comes first, since the view reads every id's name through it.
	tables.records[componentId] = Registered(cloned.get, typeSize, hooks);
	if (fp.hashtable.insertNew(ByName(tables.records.slice), tables.byName, componentId) is null) {
		fp.string.free(tables.records[componentId].name);
		tables.records[componentId] = Registered.init;
		return fp.pointer.notFound;
	}

	assert(*fp.hashtable.find(ByName(tables.records.slice), tables.byName, name) == componentId, "registered name reads back as another id");
	assert(validateTables(tables), "registry invariants violated after registration");
	return componentId;
}

private template decimal(size_t number) {
	static if (number < 10) enum decimal = "0123456789"[number .. number + 1];
	else enum decimal = decimal!(number / 10) ~ decimal!(number % 10);
}


version(unittest) {
	private struct Twin { int value; }
}

@system unittest {
	// componentId records each type's hooks; plain data gets none, and only a type holding pointers is opaque.
	static struct Owns {
		int* pointer;
		void finalize() @nogc nothrow { pointer = null; }
	}
	static struct Refers {
		EntityId target;
		static void remapEntities(ref Refers self, const(EntityId)[] remap) @nogc nothrow {
			if (self.target < remap.length) self.target = remap[self.target];
		}
	}
	static struct Plain { int value; }

	immutable owns = hooksOf(componentId!Owns());
	assert(owns.finalizer !is null, "a type with finalize gets a finalizer");
	assert(owns.remapFunction is null, "a type without remapEntities gets no remap hook");
	assert(owns.opaque, "a type holding a pointer is opaque");
	Owns held = Owns(cast(int*) 1);
	owns.finalizer(cast(inout(ubyte)[]) (cast(ubyte*) &held)[0 .. Owns.sizeof]);
	assert(held.pointer is null, "the registered finalizer ran the type's finalize");

	immutable refers = hooksOf(componentId!Refers());
	assert(refers.finalizer is null, "a type without finalize gets no finalizer");
	assert(refers.remapFunction !is null, "a type with remapEntities gets a remap hook");
	Refers referring = Refers(1);
	immutable EntityId[2] remap = [0, 5];
	refers.remapFunction(&referring, remap[]);
	assert(referring.target == 5, "the registered remap hook relabelled the held entity");

	immutable plain = hooksOf(componentId!Plain());
	assert(plain.finalizer is null, "plain data gets no finalizer");
	assert(plain.remapFunction is null, "plain data gets no remap hook");
	assert(!plain.opaque, "plain data is not opaque");
	assert(plain.serializeFunction is null, "plain data gets no serialize hook");
	assert(plain.deserializeFunction is null, "plain data gets no deserialize hook");

	static struct Encoded {
		int value;
		static bool serialize(const ref Encoded self, ref fp.dynarray.DynamicArray!ubyte out_) @nogc nothrow { return fp.dynarray.pushBack(out_, cast(ubyte) self.value); }
		static bool deserialize(ref Encoded self, ref const(ubyte)[] data) @nogc nothrow {
			if (data.length == 0) return false;
			self.value = data[0];
			data = data[1 .. $];
			return true;
		}
	}
	immutable encoded = hooksOf(componentId!Encoded());
	assert(encoded.serializeFunction !is null, "a serializable type gets a serialize hook");
	assert(encoded.deserializeFunction !is null, "a serializable type gets a deserialize hook");
	fp.dynarray.DynamicArray!ubyte bytes;
	scope(exit) fp.dynarray.free(bytes);
	Encoded source = Encoded(9), decoded;
	assert(encoded.serializeFunction(&source, bytes), "serialization succeeded");
	const(ubyte)[] data = fp.dynarray.slice(bytes);
	assert(encoded.deserializeFunction(&decoded, data), "the deserialize hook accepts what serialize wrote");
	assert(data.length == 0, "deserialize consumed every byte");
	assert(decoded.value == 9, "the value round-trips");

	assert(hooksOf(fp.pointer.notFound) == Hooks.init, "an unknown id has no hooks");
}

@system unittest {
	// Registration and lookup by name, size and id.
	struct Foo { int value; }
	struct Bar { float value; }

	assert(register!(Foo, Bar, int)(), "several types register at once");

	immutable fooId = componentId!Foo();
	immutable barId = componentId!Bar();
	immutable intId = componentId!int();
	assert(fooId != barId, "distinct types get distinct ids");
	assert(barId != intId, "a built-in type gets its own id");
	assert(componentId!Foo() == fooId, "a registered type keeps its id");

	assert(idOf(componentName!Foo.ptr) == fooId, "a type's id is found by its name");
	assert(idOf(componentName!Bar.ptr) == barId, "another type's id is found by its name");
	assert(idOf("int") == intId, "component id lookup matches registered id");
	assert(idOf("nonexistent") == fp.pointer.notFound, "unknown component name returns notFound");
	// A C string preceded by bytes that look like a fat-pointer header, as an `allocate` block can be, is still read to its terminator.
	{
		ubyte[fp.pointer.Header.sizeof + 4] buffer;
		*cast(fp.pointer.Header*) buffer.ptr = fp.pointer.Header(fp.pointer.PointerType.heap, 1);
		buffer[fp.pointer.Header.sizeof .. $] = cast(const(ubyte)[]) "int\0";
		assert(idOf(cast(char*) buffer.ptr + fp.pointer.Header.sizeof) == intId, "a name after header-like bytes is read to its terminator");
	}

	assert(elementSizeOf(fooId) == Foo.sizeof, "the element size is the type's size");
	assert(elementSizeOf(barId) == Bar.sizeof, "another element size is its type's size");
	assert(elementSizeOf(fp.pointer.notFound) == fp.pointer.notFound, "an unknown id has no element size");

	assert(fp.string.equal(nameOf(fooId), componentName!Foo), "nameOf returns the registered name");

	immutable taggedFooId = componentId!(Foo, 1)();
	assert(taggedFooId != fooId, "a type with a unique tag gets its own id");
	assert(idOf((componentName!Foo ~ "#1").ptr) == taggedFooId, "component id lookup matches registered id");
	static assert(componentName!(Foo, 12) == componentName!Foo ~ "#12", "an indexed component's name ends in #index");

	// Names are fully qualified, so two types sharing a short name register as two components.
	struct Twin { long value; }
	alias Outer = .Twin;
	static assert(componentName!Outer == "ecrs.registry.Twin", "a nested component is named by its module and type");
	static assert(componentName!Twin != componentName!Outer, "distinct nested types have distinct component names");
	immutable outer = componentId!Outer();
	immutable inner = componentId!Twin();
	assert(outer != inner, "same-named types in different scopes get distinct ids");
	assert(idOf(componentName!Outer.ptr) == outer, "the module-level type is found by its qualified name");
	assert(idOf(componentName!Twin.ptr) == inner, "the nested type is found by its qualified name");
	assert(elementSizeOf(inner) == long.sizeof, "the nested type's element size is its own");
}

@system unittest {
	// Traits ride on the relation's shape, and each change advances the epoch; `Binary` stands in for `ecrs.relation.Relation!1`.
	static struct Binary {
		enum bool isDynamic = false, holdsTerms = false;
		EntityId[1] related;
	}
	immutable id = componentId!Binary();
	assert(hooksOf(id).shape == RelationShape(1, false), "a fixed binary relation registers its shape");

	immutable epoch = traitsGeneration();
	setRelationTraits(id, RelationTrait.transitive | RelationTrait.reflexive);
	assert(hooksOf(id).shape.traits == (RelationTrait.transitive | RelationTrait.reflexive), "setting traits records them on the shape");
	assert(traitsGeneration() == epoch + 1, "traits generation incremented");
	setRelationTraits!Binary(0);
	assert(hooksOf(id).shape.traits == 0, "clearing traits removes them from the shape");
}

@system unittest {
	// Racing first uses of one type agree on a single id, and racing first uses of distinct types get distinct ones.
	static import bc.threadpool;
	static struct Racer { int value; }
	static struct Result { ComponentId same, distinct; }
	static ComponentId distinctId(size_t i)() @nogc nothrow {
		static struct Distinct { int value; }
		return componentId!(Distinct, i)();
	}
	static void race(void* argument) @nogc nothrow {
		auto result = cast(Result*) argument;
		result.same = componentId!Racer();
	}
	enum jobs = 16;

	auto pool = bc.threadpool.create(8);
	assert(pool !is null, "thread pool created");
	scope(exit) bc.threadpool.free(pool);
	Result[jobs] results;
	bc.threadpool.Job[jobs] work;
	foreach (i; 0 .. jobs) work[i] = bc.threadpool.Job(&race, &results[i]);
	assert(bc.threadpool.run(pool, work[]), "thread pool executed batch");
	foreach (ref result; results)
		assert(result.same == results[0].same, "racing first uses of one type agree on its id");
	assert(idOf(componentName!Racer.ptr) == results[0].same, "the raced type is found by its name");

	static void raceDistinct(void* argument) @nogc nothrow {
		auto result = cast(Result*) argument;
		static foreach (i; 0 .. jobs)
			if (result.distinct == i) {
				result.distinct = distinctId!i();
				return;
			}
	}
	foreach (i; 0 .. jobs) {
		results[i].distinct = i;
		work[i] = bc.threadpool.Job(&raceDistinct, &results[i]);
	}
	assert(bc.threadpool.run(pool, work[]), "thread pool executed batch");
	foreach (i; 0 .. jobs)
		foreach (other; i + 1 .. jobs)
			assert(results[i].distinct != results[other].distinct, "racing distinct types get distinct ids");
}

@system unittest {
	// free tears every table down and restarts ids, and cached ids register afresh.
	static import fp.testing;
	static struct Cached { int value; }
	immutable cached = componentId!Cached();
	immutable id = registerType("FreeRegistryTest", freshId(), 8);
	assert(idOf("FreeRegistryTest") == id, "component id lookup matches registered id");
	assert(elementSizeOf(id) == 8, "the manually registered size is recorded");

	free();

	assert(idOf("FreeRegistryTest") == fp.pointer.notFound, "unknown component name returns notFound");
	assert(elementSizeOf(id) == fp.pointer.notFound, "free forgets element sizes");
	assert(nameOf(id) is null, "free forgets names");
	assert(nameOf(cached) is null, "free forgets cached ids' names");

	immutable reregistered = registerType("FreeRegistryTest", freshId(), 4);
	assert(reregistered == 0, "free restarts ids at 0");
	assert(idOf("FreeRegistryTest") == reregistered, "component id lookup matches registered id");
	assert(elementSizeOf(reregistered) == 4, "re-registration records the new size");
	immutable recached = componentId!Cached();
	assert(recached == 1, "a cached id registers afresh after free");
	assert(idOf(componentName!Cached.ptr) == recached, "the re-registered cached type is found by its name");

	// With the tables gone, every allocation registration makes can fail; each failure leaves no trace.
	free();
	static struct Fragile { int value; }
	bool registered = false;
	foreach (allowed; 0 .. 64) {
		auto previous = fp.testing.limitAllocations(allowed);
		immutable fragile = componentId!Fragile();
		fp.testing.restoreAllocator(previous);
		if (fragile == fp.pointer.notFound) {
			assert(idOf(componentName!Fragile.ptr) == fp.pointer.notFound, "a refused registration leaves no name behind");
			continue;
		}
		assert(idOf(componentName!Fragile.ptr) == fragile, "the registered type is found by its name");
		assert(elementSizeOf(fragile) == Fragile.sizeof, "the registered element size is the type's size");
		registered = true;
		break;
	}
	assert(registered, "registration succeeded within the allocation budget");

	// Registering enough names grows the tables, so the sweep also fails each insert in turn, which must roll back the earlier ones.
	static foreach (index; 0 .. 32) {{
		enum name = "Fragile" ~ decimal!index;
		bool grown = false;
		foreach (allowed; 0 .. 64) {
			auto previous = fp.testing.limitAllocations(allowed);
			immutable grownId = registerType(name, freshId(), 4);
			fp.testing.restoreAllocator(previous);
			if (grownId == fp.pointer.notFound) {
				assert(idOf(name.ptr) == fp.pointer.notFound, "a refused registration rolls back its name");
				continue;
			}
			assert(idOf(name.ptr) == grownId, "a registration that grew the tables is found by name");
			assert(elementSizeOf(grownId) == 4, "a registration that grew the tables keeps its size");
			assert(fp.string.equal(nameOf(grownId), name), "nameOf returns the name that grew the tables");
			grown = true;
			break;
		}
		assert(grown, "every name registered within the allocation budget");
	}}
	free();
	assert(validateInvariants(), "empty registry violates invariants");
	assert(registerType("SparseGap", 3, 4) == 3, "sparse registration succeeded");
	assert(validateInvariants(), "sparse registry violates invariants");
	free();

	// Attaching another registry re-resolves cached ids and reuses already-registered names across DSO boundaries.
	static struct SharedAcrossDso { long payload; }
	immutable localId = componentId!SharedAcrossDso();
	RegistryState hostState;
	attachRegistry(&hostState);
	assert(registryHandle() is &hostState, "attachRegistry activates supplied registry");
	attachRegistry(&hostState);
	immutable preRegistered = registerType(componentName!SharedAcrossDso, 7, SharedAcrossDso.sizeof, hooksFor!SharedAcrossDso());
	assert(preRegistered == 7, "pre-registers component name in attached registry");
	assert(componentId!SharedAcrossDso() == 7, "componentId reuses existing id in attached registry");
	free();
	attachRegistry(null);
	assert(registryHandle() is &defaultState, "null handle restores default registry");
	assert(componentId!SharedAcrossDso() == localId, "restored registry keeps original component id");
	free();
}
