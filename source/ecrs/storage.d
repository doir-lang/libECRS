/// Per-component-type backing storage (`Storage`) and the `Tag` marker for zero-sized tag components.
///
/// Components are stored in an `fp.pagedarray`, so a component's memory address stays stable even as more components are added.
/// Each slot tracks its owning entity id for O(1) reverse lookup.
/// Removing a component leaves a reusable hole instead of shifting other elements; only `reorder` and the sort functions relocate elements and trim trailing holes.
///
/// Component lifetimes follow `fp.lifecycle`: types with a `finalize()` method or destructor are finalized once when removed or when the storage is freed.
module ecrs.storage;

static import bc.platform;
static import core.atomic;
static import ecrs.registry;
public import ecrs.registry : ComponentId, EntityId, invalidEntity;
static import fp.algorithms;
static import fp.dynarray;
import fp.dynarray : back, capacity, clear, growToSize, pushBack, removeLast, reserve, size, slice;
static import fp.lifecycle;
static import fp.pagedarray;
import fp.pagedarray : grow, removeLast, size, swap;
static import fp.pointer;
static import std.algorithm.sorting;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// One entity's index list: a dynarray holding, for each component id, `Storage.absent` or the slot of the entity's component in that component's storage.
/// Slots are 32-bit, since an entity's list runs to the highest component id it has and most of a large store is these lists.
alias IndexList = fp.dynarray.DynamicArray!uint;

/// Every entity's index list, as a dynarray indexed by entity id.
alias IndexTable = fp.dynarray.DynamicArray!IndexList;

/// Opt-in marker for zero-sized tag components, which carry no per-entity payload.
///
/// Examples:
/// ---
/// static struct Selected { Tag tag; alias tag this; }
/// static assert(isTag!Tag);
/// static assert(isTag!Selected);
/// ---
struct Tag {
	/// Compile-time marker read by `isTag`.
	enum isTag = true;
}

/// Whether `T` is a tag component, as `Tag` marks one.
///
/// Params:
///   T = Type to test for tag status.
///
/// Examples:
/// ---
/// static assert(isTag!Tag);
/// static assert(!isTag!int);
/// ---
template isTag(T) {
	static if (__traits(hasMember, T, "isTag"))
		enum isTag = T.isTag;
	else
		enum isTag = false;
}

/// The single shared instance of tag component `T`.
///
/// Params:
///   T = Tag component type.
///
/// Returns: Reference to the single shared instance of `T`.
///
/// Examples:
/// ---
/// assert(&tagValue!Tag() is &tagValue!Tag());
/// ---
ref T tagValue(T)() if (isTag!T) {
	__gshared T value;
	return value;
}

/// Orders two type-erased components.
alias LessFunction = bool function(const(void)* left, const(void)* right) @nogc nothrow;

/// Orders two type-erased components, given their owning entities too.
alias LessWithEntityFunction = bool function(const(void)* left, EntityId leftOwner, const(void)* right, EntityId rightOwner) @nogc nothrow;

/// Type-erased backing storage for one component type, operated on by this module's functions.
///
/// It is plain data: `Context` keeps these in an `fp.dynarray`, which relocates them as bytes, and that never moves the components, which sit in pages it points to.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// assert(validateInvariants(storage));
/// assert(empty(storage));
/// ---
struct Storage {
	/// The `elementSize` of a storage not yet created, and what a caller passes as an element size it does not know, so it is not checked.
	enum size_t unknownSize = size_t.max;
	/// The slot `detach` returns for an absent component.
	enum size_t noSlot = size_t.max;
	/// The index-list entry of an absent component; every slot is below it.
	enum uint absent = uint.max;

	/// Paged backing storage holding component bytes; `unknownSize` marks an uncreated storage.
	fp.pagedarray.PagedArray elements = fp.pagedarray.PagedArray(unknownSize);
	/// Parallel array of owning entity ids; `invalidEntity` marks a hole.
	fp.dynarray.DynamicArray!EntityId slotOwners;
	/// Free slot indices reused before `elements` grows.
	fp.dynarray.DynamicArray!uint holes;
	/// Optional entity-remapping hook for this component type.
	ecrs.registry.RemapFunction remapFunction = null;
	/// Atomic change counter exposed via `generation`.
	size_t changes = 0;
	/// Number of live components stored.
	uint live = 0;
	/// End of the pre-reserved slot range during concurrent writes.
	uint claimLimit = 0;
	/// Start of the pre-reserved slot range during concurrent writes.
	uint claimBase;
	/// Atomic next-slot cursor handed out by concurrent `add`.
	uint claimNext;
	/// Atomic flag tracking whether `generation` observed the latest `changes`.
	bool observed = true;
	/// Whether the open transaction has recorded this storage's restore point.
	bool journaled = false;
	/// Whether change counting is deferred until `endQuiet`.
	bool quiet;
	/// Atomic flag recording whether any mutable access occurred while quiet.
	bool touchedQuietly;

	// wrapper: exposes elements.elementSize without duplicating the field on Storage
	/// Bytes per component, or `unknownSize` when not yet created.
	///
	/// Returns: Element byte size, or `Storage.unknownSize` before creation.
	///
	/// Examples:
	/// ---
	/// Storage storage = create(int.sizeof);
	/// scope(exit) free(storage);
	/// assert(storage.elementSize == int.sizeof);
	/// ---
	@property size_t elementSize() const @nogc nothrow { return elements.elementSize; }
}


// --- lifetime ----------------------------------------------------------------

/// An empty storage of `elementSize`-byte components, whose lifetimes `finalizer` ends and whose entity ids `remapFunction` relabels, either of which may be null.
/// Allocates nothing until the first `add`, so it cannot fail.
///
/// Params:
///   elementSize = Byte size of each component element.
///   finalizer = Optional finalizer ending component lifetimes on removal or free.
///   remapFunction = Optional callback relabeling entity ids during renumbering.
///
/// Returns: Empty `Storage` configured for `elementSize`-byte components.
///
/// Examples:
/// ---
/// static struct Owner { int* data; void finalize() @nogc nothrow { data = null; } }
/// Storage storage = create(Owner.sizeof, fp.lifecycle.finalizerOf!Owner());
/// assert(storage.elementSize == Owner.sizeof);
/// free(storage);
/// ---
Storage create(size_t elementSize, fp.lifecycle.Finalizer finalizer = null, ecrs.registry.RemapFunction remapFunction = null) {
	assert(elementSize != Storage.unknownSize, "element size must be known");

	Storage self;
	self.elements = fp.pagedarray.create(elementSize);
	self.elements.finalizer = finalizer;
	self.remapFunction = remapFunction;

	assert(validateInvariants(self), "new storage violates invariants");
	assert(self.live == 0, "new storage is not empty");
	return self;
}

/// Ends every component's lifetime and frees what `self` owns, leaving it as `Storage.init`.
/// Index lists still naming its slots must be freed or reset too.
///
/// Params:
///   self = Storage to finalize and free.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// free(storage);
/// assert(storage.elementSize == Storage.unknownSize);
/// ---
void free(ref Storage self) @trusted {
	assert(!self.claimLimit, "freeing storage with claims still open");
	assert(validateInvariants(self), "storage invariants violated before free");

	// Holes are empty, which `fp.lifecycle` requires finalizing to accept.
	fp.pagedarray.free(self.elements);
	fp.dynarray.free(self.slotOwners);
	fp.dynarray.free(self.holes);
	self = Storage.init;

	assert(validateInvariants(self), "freed storage violates invariants");
}


// --- add, remove and access --------------------------------------------------

/// Gives entity `entity` an empty, zero-filled slot for component `componentId`, reusing a hole if there is one, and records it in `entity`'s index list, which `indexTable` must already have.
/// `entity` must not have this component yet.
///
/// Params:
///   self = Storage receiving the new component slot.
///   componentId = Registered component type identifier.
///   indexTable = Entity component index table.
///   entity = Entity identifier.
///
/// Returns: The slot, or null if allocation fails, leaving `self` as it was; `entity`'s index list may have grown, its new entries `Storage.absent`.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// immutable id = ecrs.registry.componentId!int();
/// int* component = cast(int*) add(storage, id, indices, 1);
/// assert(component !is null);
/// assert(*component == 0);
/// assert(indices[1][id] == 0);
/// fp.dynarray.free(indices);
/// ---
void* add(ref Storage self, ComponentId componentId, ref IndexTable indexTable, EntityId entity) @trusted {
	assert(entity != invalidEntity, "adding component to invalid entity");
	assert(entity < indexTable.size, "adding component to entity past table");

	if (!ensureIndexSlot(indexTable[entity], componentId)) return null;
	assert(indexTable[entity][componentId] == Storage.absent, "adding component entity already has");
	if (self.claimLimit) {
		// Concurrent writes: slots were made beforehand, so taking one moves nothing another thread reads.
		immutable claimed = core.atomic.atomicOp!"+="(bc.platform.asShared(self.claimNext), 1) - 1;
		assert(claimed < self.claimLimit, "more concurrent additions than reserved");
		assert(claimed >= self.claimBase, "claimed slot below claim base");
		assert(self.slotOwners[claimed] == invalidEntity, "claimed slot already owned");
		self.slotOwners[claimed] = entity;
		indexTable[entity][componentId] = cast(uint) claimed;
		void* component = fp.pagedarray.get(self.elements, claimed);
		fp.lifecycle.fill((cast(ubyte*) component)[0 .. self.elementSize], 0);
		return component;
	}

	assert(validateInvariants(self), "storage invariants violated before add");
	size_t slot;
	if (self.holes.size > 0) {
		slot = *self.holes.back;
		cast(void) self.holes.removeLast();
	} else {
		if (!self.slotOwners.pushBack(invalidEntity)) return null;
		if (self.elements.grow(1) is null) {
			cast(void) self.slotOwners.removeLast();
			return null;
		}
		slot = slotCount(self) - 1;
	}
	assert(slot < Storage.absent, "storage slots must stay below Storage.absent");
	assert(self.slotOwners[slot] == invalidEntity, "component added over live slot");
	self.slotOwners[slot] = entity;
	indexTable[entity][componentId] = cast(uint) slot;
	++self.live;

	void* component = getForWriting(self, slot);
	fp.lifecycle.fill((cast(ubyte*) component)[0 .. self.elementSize], 0);

	assert(validateInvariants(self), "storage invariants violated after add");
	return component;
}

/// Ditto, for component `(T, unique)`, with the slot holding `T.init`.
/// Returns null also if `T` cannot be registered.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// int* component = add!int(storage, indices, 1);
/// assert(component !is null);
/// *component = 7;
/// assert(ecrs.storage.get!int(storage, 0) == 7);
/// fp.dynarray.free(indices);
/// ---
template add(T, size_t unique = 0) {
	T* add(ref Storage self, ref IndexTable indexTable, EntityId entity) @trusted {
		assert(self.elementSize == T.sizeof, "adding component of wrong type");

		immutable id = ecrs.registry.componentId!(T, unique)();
		if (id == fp.pointer.notFound) return null;
		auto component = cast(T*) .add(self, id, indexTable, entity);
		if (component is null) return null;
		T value = T.init;
		fp.lifecycle.moveInto(*component, value);
		return component;
	}
}

/// Adds bit-moveable component `(T, unique)` to the contiguous entity run `firstEntity .. firstEntity + values.length`, copying `values[i]` into entity `firstEntity + i` in a single batch growth pass.
/// Reuses existing holes first, then grows `elements` and `slotOwners` once and copies page-aligned chunks directly.
/// None of the target entities may already have component `(T, unique)`.
///
/// Returns false if allocation fails or `T` cannot be registered, leaving `self` unchanged; entity index lists may have grown with `Storage.absent` entries.
///
/// Params:
///   T = Bit-moveable component type (`fp.lifecycle.isBitMoveable!T`).
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 5) !is null);
/// immutable int[3] values = [10, 20, 30];
/// assert(addBatch!int(storage, indices, 1, values[]));
/// assert(liveCount(storage) == 3);
/// assert(ecrs.storage.get!int(storage, 0) == 10);
/// assert(ecrs.storage.get!int(storage, 2) == 30);
/// fp.dynarray.free(indices);
/// ---
template addBatch(T, size_t unique = 0) if (fp.lifecycle.isBitMoveable!T) {
	bool addBatch(ref Storage self, ref IndexTable indexTable, EntityId firstEntity, const(T)[] values) @trusted {
		assert(self.elementSize == T.sizeof, "adding component batch of wrong type");
		assert(!self.claimLimit, "batch adding while concurrent claims are open");
		assert(firstEntity != invalidEntity, "batch adding starting at invalidEntity");
		assert(firstEntity + values.length <= indexTable.size, "batch adding past entity table");
		assert(validateInvariants(self), "storage invariants violated before addBatch");

		immutable count = values.length;
		if (count == 0) return true;
		immutable id = ecrs.registry.componentId!(T, unique)();
		if (id == fp.pointer.notFound) return false;
		foreach (i; 0 .. count) {
			immutable entity = cast(EntityId)(firstEntity + i);
			if (!ensureIndexSlot(indexTable[entity], id)) return false;
			assert(indexTable[entity][id] == Storage.absent, "batch adding component entity already has");
		}

		immutable reused = count < self.holes.size ? count : self.holes.size;
		immutable appended = count - reused;
		immutable baseSlot = slotCount(self);
		assert(baseSlot + appended < Storage.absent, "storage slots must stay below Storage.absent");
		if (appended > 0) {
			if (fp.dynarray.reserveAtLeast(self.slotOwners, baseSlot + appended) is null) return false;
			if (self.elements.grow(appended) is null) return false;
			cast(void) self.slotOwners.growToSize(baseSlot + appended); // reserved above
		}

		foreach (i; 0 .. reused) {
			immutable slot = *self.holes.back;
			cast(void) self.holes.removeLast();
			immutable entity = cast(EntityId)(firstEntity + i);
			assert(self.slotOwners[slot] == invalidEntity, "batch reused live slot");
			self.slotOwners.ptr[slot] = entity;
			indexTable.ptr[entity].ptr[id] = slot;
			*cast(T*) fp.pagedarray.get(self.elements, slot) = values[i];
		}

		if (appended > 0) {
			auto ownersPtr = self.slotOwners.ptr + baseSlot;
			auto indexRows = indexTable.ptr + firstEntity + reused;
			foreach (i; 0 .. appended) {
				immutable slot = cast(uint)(baseSlot + i);
				ownersPtr[i] = cast(EntityId)(firstEntity + reused + i);
				indexRows[i].ptr[id] = slot;
			}
			copyValuesToPages!T(self.elements, baseSlot, values[reused .. $]);
		}

		self.live += cast(uint) count;
		touch(self);
		assert(validateInvariants(self), "storage invariants violated after addBatch");
		return true;
	}
}

/// Ends entity `entity`'s component `componentId`'s lifetime and releases its slot.
/// No other component moves: the last slot is popped, and any other becomes a hole.
///
/// Returns false, changing nothing, if `entity` has no such component; it cannot otherwise fail.
///
/// Params:
///   self = Storage to remove entity `entity`'s component from.
///   componentId = Registered component type identifier.
///   indexTable = Entity component index table.
///   entity = Entity identifier.
///
/// Returns: True on success, or false if hole tracking allocation failed.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// immutable id = ecrs.registry.componentId!int();
/// assert(add(storage, id, indices, 1) !is null);
/// assert(remove(storage, id, indices, 1));
/// assert(!remove(storage, id, indices, 1));
/// assert(empty(storage));
/// fp.dynarray.free(indices);
/// ---
bool remove(ref Storage self, ComponentId componentId, ref IndexTable indexTable, EntityId entity) @trusted {
	assert(validateInvariants(self), "storage invariants violated before remove");

	immutable live = self.live;
	immutable slot = detach(self, componentId, indexTable, entity);
	if (slot == Storage.noSlot) return false;
	release(self, slot);

	assert(self.live == live - 1, "removal did not end one component");
	assert(validateInvariants(self), "storage invariants violated after remove");
	return true;
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// assert(add!int(storage, indices, 1) !is null);
/// assert(remove!int(storage, indices, 1));
/// fp.dynarray.free(indices);
/// ---
template remove(T, size_t unique = 0) {
	bool remove(ref Storage self, ref IndexTable indexTable, EntityId entity) {
		return .remove(self, ecrs.registry.componentId!(T, unique)(), indexTable, entity);
	}
}


/// The component in slot `slot`, which must be below `slotCount(self)`, for reading; the typed form checks that `T` is the right size.
/// Reading counts no change.
///
/// Params:
///   self = Read-only storage to index.
///   slot = Slot index below `slotCount(self)`.
///
/// Returns: Read-only pointer to the component in slot `slot`.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// *add!int(storage, indices, 1) = 5;
/// immutable before = generation(storage);
/// assert(*cast(const(int)*) ecrs.storage.get(storage, 0) == 5);
/// assert(ecrs.storage.get!int(storage, 0) == 5);
/// assert(generation(storage) == before);
/// fp.dynarray.free(indices);
/// ---
const(void)* get(const ref Storage self, size_t slot) {
	assert(validateInvariants(self), "storage invariants violated");
	assert(slot < self.elements.size, "reading past storage");

	return fp.pagedarray.get(self.elements, slot);
}
/// Ditto
///
/// Params:
///   T = Component type to read.
///   self = Storage to read from.
///   slot = Zero-based slot index.
///
/// Returns: Const reference to the typed component at slot `slot`.
ref const(T) get(T)(const ref Storage self, size_t slot) @trusted {
	assert(T.sizeof == self.elementSize, "reading component as wrong type");
	assert(slot < slotCount(self), "reading past storage");
	assert(self.slotOwners[slot] != invalidEntity, "reading a hole");

	return *cast(const(T)*) get(self, slot);
}

/// The component in slot `slot`, which must be below `slotCount(self)`, for writing: counts a change, since the caller may write through it.
/// The typed form checks that `T` is the right size.
///
/// Params:
///   self = Storage to index for writing.
///   slot = Slot index below `slotCount(self)`.
///
/// Returns: A pointer to the component, valid until the storage grows or is sorted.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// *add!int(storage, indices, 1) = 5;
/// immutable before = generation(storage);
/// ecrs.storage.getForWriting!int(storage, 0) = 6;
/// assert(ecrs.storage.get!int(storage, 0) == 6);
/// assert(generation(storage) > before);
/// fp.dynarray.free(indices);
/// ---
void* getForWriting(ref Storage self, size_t slot) @trusted {
	assert(validateInvariants(self), "storage invariants violated");
	assert(slot < self.elements.size, "writing past storage");

	// No assert compares generations around `touch`: another writer may take the observation and advance the count after this thread looks.
	touch(self);
	return fp.pagedarray.get(self.elements, slot);
}
/// Ditto
///
/// Params:
///   T = Component type to access mutably.
///   self = Storage to write into.
///   slot = Zero-based slot index.
///
/// Returns: Mutable reference to the typed component at slot `slot`.
ref T getForWriting(T)(ref Storage self, size_t slot) @trusted {
	assert(T.sizeof == self.elementSize, "writing component as wrong type");
	assert(slot < slotCount(self), "writing past storage");
	assert(self.slotOwners[slot] != invalidEntity, "writing a hole");

	return *cast(T*) getForWriting(self, slot);
}


// --- inspection and invariants -----------------------------------------------

/// The number of slots, holes included; valid slots are `0 .. slotCount(self)`.
///
/// Params:
///   self = Storage to query.
///
/// Returns: Total number of slots including holes.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// assert(slotCount(storage) == 0);
/// free(storage);
/// ---
size_t slotCount(const ref Storage self) @trusted {
	assert(validateInvariants(self), "storage invariants violated");

	return self.slotOwners.size;
}

/// The number of slots holding a component.
///
/// Params:
///   self = Storage to query.
///
/// Returns: Number of live (non-hole) component slots.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// assert(liveCount(storage) == 0);
/// free(storage);
/// ---
size_t liveCount(const ref Storage self) {
	assert(validateInvariants(self), "storage invariants violated");

	return self.live;
}

/// Whether no slot holds a component.
///
/// Params:
///   self = Storage to query.
///
/// Returns: True if no live component slots exist.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// assert(empty(storage));
/// free(storage);
/// ---
bool empty(const ref Storage self) {
	assert(validateInvariants(self), "storage invariants violated");

	return self.live == 0;
}

/// Each slot's owner, `invalidEntity` for a hole: the entities that have this component.
///
/// Params:
///   self = Storage to query.
///
/// Returns: Slice of slot owners, with `invalidEntity` marking holes.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// assert(slotOwnersOf(storage).length == 0);
/// free(storage);
/// ---
const(EntityId)[] slotOwnersOf(const ref Storage self) @trusted {
	assert(validateInvariants(self), "storage invariants violated");

	return self.slotOwners.slice;
}

/// The owner of `slot`, which must be below `slotCount(self)`, or `invalidEntity` for a hole.
///
/// Params:
///   self = Storage to query.
///   slot = Storage slot index.
///
/// Returns: Owning `EntityId` of `slot`, or `invalidEntity` for a hole.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// assert(add(storage, ecrs.registry.componentId!int(), indices, 1) !is null);
/// assert(owner(storage, 0) == 1);
/// fp.dynarray.free(indices);
/// ---
EntityId owner(const ref Storage self, size_t slot) @trusted {
	assert(slot < slotCount(self), "owner of slot past storage");
	assert(self.slotOwners[slot] == invalidEntity || self.slotOwners[slot] < EntityId.max, "slot owned by invalid id");

	return self.slotOwners[slot];
}

/// A counter that advances on a change to `self`, including an access through `getForWriting`, since its caller may write through the pointer; reads through `get` leave it alone.
/// Equal generations mean unchanged contents: a change made after a call to `generation` advances the counter past what that call returned, while changes nobody has observed in between share one step.
/// Atomic, because parallel schedules may write distinct entities at once.
///
/// Params:
///   self = Storage to query.
///
/// Returns: Generation counter incremented whenever `self` is modified.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// immutable before = generation(storage);
/// assert(add!int(storage, indices, 1) !is null);
/// assert(generation(storage) > before);
/// fp.dynarray.free(indices);
/// ---
size_t generation(const ref Storage self) @trusted {
	assert(validateInvariants(self), "storage invariants violated");

	// Marking the count seen is not a change to the contents, so it writes through the const view.
	auto observed = &(cast(Storage*) &self).observed;
	if (!core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(bc.platform.asShared(*observed)))
		core.atomic.atomicStore(bc.platform.asShared(*observed), true);
	return core.atomic.atomicLoad(bc.platform.asShared(self.changes));
}

/// Whether `self` satisfies every storage invariant: owners match elements in count, holes stay within slots, and live or claim bounds are consistent.
///
/// Params:
///   self = Storage to validate.
///
/// Returns: True if all slot, owner, hole, and claim invariants hold.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// assert(validateInvariants(storage));
/// ---
bool validateInvariants(ref const Storage self) @trusted {
	if (self.elementSize == Storage.unknownSize)
		return self.elements.size == 0 && self.slotOwners.size == 0
			&& self.holes.size == 0 && self.live == 0 && self.claimLimit == 0
			&& !self.journaled;
	immutable slots = self.slotOwners.size;
	bool ok = fp.dynarray.validateInvariants(self.slotOwners)
		&& fp.dynarray.validateInvariants(self.holes)
		&& slots == self.elements.size
		&& slots < Storage.absent
		&& self.holes.size <= slots;
	if (self.claimLimit == 0) {
		ok = ok && self.live + self.holes.size <= slots;
		ok = ok && (self.holes.size == 0 || (*self.holes.back < slots && self.slotOwners[*self.holes.back] == invalidEntity));
	} else {
		immutable next = core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(bc.platform.asShared(self.claimNext));
		ok = ok && self.claimLimit == slots && self.claimBase <= next && next <= self.claimLimit;
	}
	return ok;
}


// --- ordering ----------------------------------------------------------------

/// Applies a permutation of slots, `order[i]` being the slot whose component ends up at `i`, and trims trailing holes.
/// It moves components, so it invalidates pointers into `self`.
///
/// Returns false, changing nothing, if allocation fails.
///
/// Params:
///   self = Storage whose slots are permuted.
///   componentId = Registered component type identifier.
///   indexTable = Entity component index table.
///   order = Permutation of slot indices where `order[i]` moves to slot `i`.
///
/// Returns: True on success, or false if allocation failed.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 3) !is null);
/// immutable id = ecrs.registry.componentId!int();
/// *add!int(storage, indices, 1) = 1;
/// *add!int(storage, indices, 2) = 2;
/// immutable size_t[2] order = [1, 0];
/// assert(reorder(storage, id, indices, order[]));
/// assert(ecrs.storage.get!int(storage, 0) == 2);
/// assert(indices[2][id] == 0);
/// fp.dynarray.free(indices);
/// ---
bool reorder(ref Storage self, ComponentId componentId, ref IndexTable indexTable, const(size_t)[] order) @trusted {
	assert(order.length == slotCount(self), "order for different number of slots");
	assert(!self.claimLimit, "reordering storage with claims open");
	assert(validateInvariants(self), "storage invariants violated before reorder");

	immutable live = self.live;
	auto indices = indexTable;
	if (!fp.algorithms.applyPermutation(order, (left, right) { swapSlots(self, componentId, indices, left, right); }))
		return false;
	settleHoles(self);

	assert(self.live == live, "reorder gained or lost components");
	assert(validateInvariants(self), "storage invariants violated after reorder");
	return true;
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(reorder!int(storage, indices, null));
/// ---
template reorder(T, size_t unique = 0) {
	bool reorder(ref Storage self, ref IndexTable indexTable, const(size_t)[] order) {
		return .reorder(self, ecrs.registry.componentId!(T, unique)(), indexTable, order);
	}
}

/// Sorts the components by `less(component(left), component(right))`, ignoring their owners, and trims trailing holes.
/// It moves components, so it invalidates pointers into `self`.
///
/// Returns false, changing nothing, if allocation fails.
///
/// Params:
///   self = Storage to sort.
///   componentId = Registered component type identifier.
///   indexTable = Entity component index table.
///   less = Strict weak ordering comparator over type-erased component pointers.
///
/// Returns: True on success, or false if allocation failed.
///
/// Examples:
/// ---
/// static bool greater(const(void)* left, const(void)* right) @nogc nothrow { return *cast(const(int)*) left > *cast(const(int)*) right; }
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 3) !is null);
/// *add!int(storage, indices, 1) = 1;
/// *add!int(storage, indices, 2) = 2;
/// assert(sort(storage, ecrs.registry.componentId!int(), indices, &greater));
/// assert(ecrs.storage.get!int(storage, 0) == 2);
/// fp.dynarray.free(indices);
/// ---
bool sort(ref Storage self, ComponentId componentId, ref IndexTable indexTable, LessFunction less) @trusted {
	assert(less !is null, "null comparator");

	return sortSlots(self, componentId, indexTable, (left, right) => less(get(self, left), get(self, right)));
}

/// Ditto, by `less(component(left), owner(left), component(right), owner(right))`.
///
/// Params:
///   self = Storage to sort.
///   componentId = Registered component type identifier.
///   indexTable = Entity component index table.
///   less = Strict weak ordering comparator taking component pointers and their owners.
///
/// Returns: True on success, or false if allocation failed.
///
/// Examples:
/// ---
/// static bool byOwner(const(void)*, EntityId leftOwner, const(void)*, EntityId rightOwner) @nogc nothrow { return leftOwner > rightOwner; }
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(sort(storage, ecrs.registry.componentId!int(), indices, &byOwner));
/// ---
bool sort(ref Storage self, ComponentId componentId, ref IndexTable indexTable, LessWithEntityFunction less) @trusted {
	assert(less !is null, "null comparator");

	return sortSlots(self, componentId, indexTable,
		(left, right) => less(get(self, left), self.slotOwners[left], get(self, right), self.slotOwners[right]));
}

// wrapper: names one comparator for sort
/// Sorts component `(T, unique)`'s storage by value with `<`, as `sort` does.
///
/// Params:
///   T = Component type to sort by `<`.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 3) !is null);
/// *add!int(storage, indices, 1) = 2;
/// *add!int(storage, indices, 2) = 1;
/// assert(sortByValue!int(storage, indices));
/// assert(ecrs.storage.get!int(storage, 0) == 1);
/// fp.dynarray.free(indices);
/// ---
template sortByValue(T, size_t unique = 0) {
	bool sortByValue(ref Storage self, ref IndexTable indexTable) {
		return sort(self, ecrs.registry.componentId!(T, unique)(), indexTable, &sortByValueLess!T);
	}
}

/// Compares two type-erased `T`s with `<`.
///
/// Params:
///   T = Comparable component type.
///   left = Pointer to the first `T` value.
///   right = Pointer to the second `T` value.
///
/// Returns: True if `*cast(const(T)*) left < *cast(const(T)*) right`.
///
/// Examples:
/// ---
/// int left = 1, right = 2;
/// assert(sortByValueLess!int(&left, &right));
/// assert(!sortByValueLess!int(&right, &left));
/// ---
bool sortByValueLess(T)(const(void)* left, const(void)* right) @trusted {
	assert(left !is null, "null left operand");
	assert(right !is null, "null right operand");

	return *cast(const(T)*) left < *cast(const(T)*) right;
}

// wrapper: names one comparator for sort
/// Sorts the components into owner order, as `sort` does.
///
/// Params:
///   self = Storage to sort into ascending owner order.
///   componentId = Registered component type identifier.
///   indexTable = Entity component index table.
///
/// Returns: True on success, or false if allocation failed.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 3) !is null);
/// immutable id = ecrs.registry.componentId!int();
/// assert(add(storage, id, indices, 2) !is null);
/// assert(add(storage, id, indices, 1) !is null);
/// assert(sortByOwner(storage, id, indices));
/// assert(slotOwnersOf(storage) == [1, 2]);
/// fp.dynarray.free(indices);
/// ---
bool sortByOwner(ref Storage self, ComponentId componentId, ref IndexTable indexTable) {
	return sort(self, componentId, indexTable, &monotonicLess);
}

// wrapper: names one comparator for sort
/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(sortByOwner!int(storage, indices));
/// ---
template sortByOwner(T, size_t unique = 0) {
	bool sortByOwner(ref Storage self, ref IndexTable indexTable) {
		return sort(self, ecrs.registry.componentId!(T, unique)(), indexTable, &.monotonicLess);
	}
}


// --- package helpers ---------------------------------------------------------

/// Takes entity `entity`'s component `componentId` off `entity` without ending its lifetime: the slot keeps its bytes and reads as a hole, but no `add` reuses it until `release` frees it or `reattach` gives it back.
/// A transaction removes components this way so a rollback cannot fail.
///
/// Returns the slot, or `Storage.noSlot`, changing nothing, if `entity` has no such component.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// immutable id = ecrs.registry.componentId!int();
/// *add!int(storage, indices, 1) = 5;
/// immutable slot = detach(storage, id, indices, 1);
/// assert(slot == 0);
/// assert(empty(storage));
/// assert(owner(storage, 0) == invalidEntity);
/// reattach(storage, id, indices, 1, slot);
/// assert(ecrs.storage.get!int(storage, indices[1][id]) == 5);
/// fp.dynarray.free(indices);
/// ---
package size_t detach(ref Storage self, ComponentId componentId, ref IndexTable indexTable, EntityId entity) @trusted {
	assert(validateInvariants(self), "storage invariants violated before detach");

	if (entity >= indexTable.size) return Storage.noSlot;
	auto indices = indexTable[entity];
	if (indices.size <= componentId || indices[componentId] == Storage.absent)
		return Storage.noSlot;
	immutable size_t slot = indices[componentId];
	assert(slot < slotCount(self), "index names slot past storage");
	assert(self.slotOwners[slot] == entity, "index names slot another entity owns");
	// While claims are open the claimed slots are not yet counted live, so the count may dip below zero until endClaims.
	assert(self.live > 0 || self.claimLimit != 0, "detaching from storage with nothing live");
	indices[componentId] = Storage.absent;
	self.slotOwners[slot] = invalidEntity;
	if (self.claimLimit != 0) core.atomic.atomicOp!"-="(bc.platform.asShared(self.live), 1);
	else --self.live;
	touch(self);

	assert(validateInvariants(self), "storage invariants violated after detach");
	return slot;
}

/// Gives the slot `detach` took back to entity `entity`, whose index list must still have room for `componentId` and must not name another slot for it.
/// It cannot fail.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// immutable id = ecrs.registry.componentId!int();
/// assert(add(storage, id, indices, 1) !is null);
/// reattach(storage, id, indices, 1, detach(storage, id, indices, 1));
/// assert(liveCount(storage) == 1);
/// assert(owner(storage, 0) == 1);
/// fp.dynarray.free(indices);
/// ---
package void reattach(ref Storage self, ComponentId componentId, ref IndexTable indexTable, EntityId entity, size_t slot) @trusted {
	assert(validateInvariants(self), "storage invariants violated before reattach");
	assert(indexTable[entity].size > componentId, "index list missing component slot");
	assert(indexTable[entity][componentId] == Storage.absent, "entity already has component");
	assert(slot < slotCount(self), "reattaching slot past storage");
	assert(self.slotOwners[slot] == invalidEntity, "reattaching live slot");

	self.slotOwners[slot] = entity;
	indexTable[entity][componentId] = cast(uint) slot;
	++self.live;
	touch(self);

	assert(validateInvariants(self), "storage invariants violated after reattach");
}

/// Ends the lifetime of the component in `slot`, which no entity owns any more, and frees the slot: the last slot is popped, and any other becomes a hole.
/// It cannot fail.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// assert(add!int(storage, indices, 1) !is null);
/// release(storage, detach(storage, ecrs.registry.componentId!int(), indices, 1));
/// assert(slotCount(storage) == 0);
/// fp.dynarray.free(indices);
/// ---
package void release(ref Storage self, size_t slot) @trusted {
	assert(validateInvariants(self), "storage invariants violated before release");
	assert(slot < slotCount(self), "releasing slot past storage");
	assert(self.slotOwners[slot] == invalidEntity, "releasing live slot");

	touch(self);
	if (slot + 1 == slotCount(self)) {
		cast(void) self.slotOwners.removeLast();
		self.elements.removeLast();
		assert(validateInvariants(self), "storage invariants violated after release");
		return;
	}
	void* component = fp.pagedarray.get(self.elements, slot);
	finalizeBytes(self, component);
	// Zeroed even without a finalizer, so a hole never holds a stale value that looks live.
	fp.lifecycle.fill((cast(ubyte*) component)[0 .. self.elementSize], 0);
	// A hole missing from the list just waits for the next reorder to reclaim it.
	cast(void) self.holes.pushBack(cast(uint) slot);

	assert(validateInvariants(self), "storage invariants violated after release");
}

/// Undoes every `add` since the storage had `oldSize` slots and `oldHoles` holes, for a transaction rollback: the slots added past `oldSize` and the holes reused are taken off their owners, their components' lifetimes end, and both lists are as they were.
/// Nothing may have released a slot in between, which a transaction never does until it commits.
/// It cannot fail.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// immutable id = ecrs.registry.componentId!int();
/// assert(add(storage, id, indices, 1) !is null);
/// restore(storage, id, indices, 0, 0);
/// assert(slotCount(storage) == 0);
/// assert(indices[1][id] == Storage.absent);
/// fp.dynarray.free(indices);
/// ---
package void restore(ref Storage self, ComponentId componentId, ref IndexTable indexTable, size_t oldSize, size_t oldHoles) @trusted {
	assert(validateInvariants(self), "storage invariants violated before restore");

	immutable reusedFrom = holeCount(self);
	assert(reusedFrom <= oldHoles, "holes grew during transaction");
	assert(self.holes.capacity >= oldHoles, "hole capacity below saved count");
	assert(oldSize <= slotCount(self), "storage shrank during transaction");
	// Popping a hole leaves its slot number in place past the list's end, so the reused ones are still there to read back.
	foreach (i; reusedFrom .. oldHoles) {
		immutable slot = self.holes.ptr[i];
		if (self.slotOwners[slot] != invalidEntity) cast(void) detach(self, componentId, indexTable, self.slotOwners[slot]);
		void* component = fp.pagedarray.get(self.elements, slot);
		finalizeBytes(self, component);
		fp.lifecycle.fill((cast(ubyte*) component)[0 .. self.elementSize], 0);
	}
	if (reusedFrom < oldHoles) cast(void) self.holes.growToSize(oldHoles); // within capacity, so it keeps the slot numbers
	foreach (slot; oldSize .. slotCount(self))
		if (self.slotOwners[slot] != invalidEntity) cast(void) detach(self, componentId, indexTable, self.slotOwners[slot]);
	immutable added = slotCount(self) - oldSize;
	if (added) {
		self.elements.removeLast(added);
		cast(void) self.slotOwners.removeLast(added);
	}
	touch(self);

	assert(slotCount(self) == oldSize, "restore did not return to old slot count");
	assert(holeCount(self) == oldHoles, "restore did not return to old hole count");
	assert(validateInvariants(self), "storage invariants violated after restore");
}

/// The number of holes `add` would reuse before growing.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// assert(holeCount(storage) == 0);
/// free(storage);
/// ---
package size_t holeCount(const ref Storage self) @trusted {
	assert(validateInvariants(self), "storage invariants violated");

	return self.holes.size;
}

/// Ends the lifetime of a component of this storage's type at `component`, which need not be in the storage, leaving its bytes for the caller to zero or reuse.
///
/// Examples:
/// ---
/// static struct Owner { int* data; void finalize() @nogc nothrow { data = null; } }
/// Storage storage = create(Owner.sizeof, fp.lifecycle.finalizerOf!Owner());
/// scope(exit) free(storage);
/// Owner owner = Owner(cast(int*) 1);
/// finalizeBytes(storage, &owner);
/// assert(owner.data is null);
/// ---
package void finalizeBytes(ref Storage self, void* component) @trusted {
	assert(component !is null, "finalizing no component");

	if (self.elements.finalizer !is null)
		self.elements.finalizer(cast(inout(ubyte)[]) (cast(ubyte*) component)[0 .. self.elementSize]);
}


/// Makes `count` empty slots past the end, for `add` to hand out from any thread until `endClaims`, so that adding moves nothing another thread may read.
/// False on refusal, leaving `self` as it was.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// assert(prepareClaims(storage, 4));
/// assert(add(storage, ecrs.registry.componentId!int(), indices, 1) !is null);
/// endClaims(storage);
/// assert(slotCount(storage) == 1);
/// assert(liveCount(storage) == 1);
/// fp.dynarray.free(indices);
/// ---
package bool prepareClaims(ref Storage self, size_t count) @trusted {
	assert(!self.claimLimit, "storage prepared twice for concurrent additions");
	assert(validateInvariants(self), "storage invariants violated before prepareClaims");

	immutable base = slotCount(self);
	if (count == 0) return true;
	assert(base + count < Storage.absent, "prepared slots would exceed Storage.absent");
	if (self.slotOwners.reserve(base + count) is null || self.elements.grow(count) is null) return false;
	foreach (i; 0 .. count) cast(void) self.slotOwners.pushBack(invalidEntity); // reserved above
	self.claimBase = self.claimNext = cast(uint) base;
	self.claimLimit = cast(uint)(base + count);

	assert(slotCount(self) == self.claimLimit, "prepared slots disagree with claims");
	assert(validateInvariants(self), "storage invariants violated after prepareClaims");
	return true;
}

/// Ends what `prepareClaims` began, giving back the slots no `add` took.
/// It cannot fail.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// assert(prepareClaims(storage, 2));
/// endClaims(storage);
/// assert(slotCount(storage) == 0);
/// ---
package void endClaims(ref Storage self) @trusted {
	if (!self.claimLimit) return;
	assert(self.claimBase <= self.claimNext, "claimNext below claimBase");
	assert(self.claimNext <= self.claimLimit, "claimNext past claimLimit");
	// Claimed slots were left out of the live count, which every claim would otherwise have contended for.
	self.live += self.claimNext - self.claimBase;
	immutable unclaimed = self.claimLimit - self.claimNext;
	if (unclaimed) {
		self.elements.removeLast(unclaimed);
		cast(void) self.slotOwners.removeLast(unclaimed);
	}
	self.claimLimit = 0;
	touch(self);

	assert(validateInvariants(self), "storage invariants violated after endClaims");
}

/// Puts `self` into a quiet phase so mutable accesses defer change counting until `endQuiet`.
/// It cannot fail.
package void beginQuiet(ref Storage self) {
	assert(!self.quiet, "beginning a quiet phase that already began");

	self.quiet = true;
}

/// Ends the quiet a concurrent phase put `self` in, counting one change if it was accessed mutably meanwhile, so its generation still says whether its contents may differ.
/// It cannot fail.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 2) !is null);
/// assert(add!int(storage, indices, 1) !is null);
/// immutable before = generation(storage);
/// beginQuiet(storage);
/// ecrs.storage.getForWriting!int(storage, 0) = 5;
/// assert(generation(storage) == before);
/// endQuiet(storage);
/// assert(generation(storage) > before);
/// fp.dynarray.free(indices);
/// ---
package void endQuiet(ref Storage self) @trusted {
	assert(self.quiet, "ending a quiet phase that did not begin");

	self.quiet = false;
	if (!self.touchedQuietly) return;
	self.touchedQuietly = false;
	touch(self);
}

/// Inverts `order` into the relabelling `fp.algorithms.applyPermutation(order, ...)` performs: `remap[old]` is the index `old` ends up at.
/// Release it with `fp.pointer.allocator(remap, 0)`.
///
/// Returns null if allocation fails.
///
/// Examples:
/// ---
/// immutable size_t[3] order = [2, 0, 1];
/// EntityId* remap = buildRemap(order[]);
/// assert(remap !is null);
/// assert(remap[0 .. 3] == [1, 2, 0]);
/// cast(void) fp.pointer.allocator(remap, 0);
/// ---
package EntityId* buildRemap(const(size_t)[] order) @trusted {
	// One element at least, so an empty order still yields a pointer to free rather than a null that reads as failure.
	immutable length = order.length > 0 ? order.length : 1;
	auto remap = cast(EntityId*) fp.pointer.allocator(null, length * EntityId.sizeof);
	if (remap is null) return null;
	// Marked first so non-permutations (duplicate or out-of-range ids) leave an entry unmapped and trip the asserts.
	foreach (i; 0 .. order.length) remap[i] = EntityId.max;
	foreach (i; 0 .. order.length) {
		assert(order[i] < order.length, "entity order entry past table");
		assert(remap[order[i]] == EntityId.max, "entity order names id twice");
		remap[order[i]] = cast(EntityId) i;
	}

	foreach (i; 0 .. order.length) assert(remap[order[i]] == i, "remap does not invert order");
	return remap;
}

/// The storage half of an entity renumbering: relabels every slot's owner and, through the remap hook, every entity id the components hold.
/// Only `ecrs.context` calls it, because it alone also moves the index lists to match.
///
/// Examples:
/// ---
/// Storage storage = create(int.sizeof);
/// scope(exit) free(storage);
/// IndexTable indices;
/// assert(fp.dynarray.growToSize(indices, 3) !is null);
/// assert(add(storage, ecrs.registry.componentId!int(), indices, 1) !is null);
/// immutable EntityId[3] remap = [0, 2, 1];
/// relabel(storage, remap[]);
/// assert(owner(storage, 0) == 2);
/// fp.dynarray.free(indices);
/// ---
package void relabel(ref Storage self, const(EntityId)[] remap) @trusted {
	assert(!self.claimLimit, "relabelling storage with claims open");
	assert(validateInvariants(self), "storage invariants violated before relabel");

	touch(self);
	foreach (slot; 0 .. slotCount(self)) {
		auto slotOwner = &self.slotOwners[slot];
		if (*slotOwner == invalidEntity) continue;
		if (*slotOwner < remap.length) *slotOwner = remap[*slotOwner];
		assert(*slotOwner != invalidEntity, "remap made live slot a hole");
		if (self.remapFunction !is null) self.remapFunction(fp.pagedarray.get(self.elements, slot), remap);
	}

	assert(validateInvariants(self), "storage invariants violated after relabel");
}


// --- helpers -----------------------------------------------------------------

private void touch(ref Storage self) @trusted {
	// Advance `changes` only once per `generation` observation to avoid contention; quiet phases count once at `endQuiet`.
	if (!self.quiet) {
		if (core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(bc.platform.asShared(self.observed))
			&& core.atomic.cas(&bc.platform.asShared(self.observed), true, false))
			core.atomic.atomicOp!"+="(bc.platform.asShared(self.changes), 1);
	} else if (!core.atomic.atomicLoad!(core.atomic.MemoryOrder.raw)(bc.platform.asShared(self.touchedQuietly)))
		core.atomic.atomicStore!(core.atomic.MemoryOrder.raw)(bc.platform.asShared(self.touchedQuietly), true);
}

private void copyValuesToPages(T)(ref fp.pagedarray.PagedArray elements, size_t startSlot, const(T)[] values) @trusted {
	immutable pageSize = size_t(1) << elements.pageShift;
	immutable pageMask = pageSize - 1;
	size_t slot = startSlot;
	size_t sourceOffset = 0;
	while (sourceOffset < values.length) {
		immutable pageIndex = slot >> elements.pageShift;
		immutable inPage = slot & pageMask;
		immutable pageRoom = pageSize - inPage;
		immutable remaining = values.length - sourceOffset;
		immutable chunk = remaining < pageRoom ? remaining : pageRoom;
		auto target = (cast(T*) elements.pages.ptr[pageIndex]) + inPage;
		const sourcePtr = values.ptr + sourceOffset;
		foreach (i; 0 .. chunk)
			target[i] = sourcePtr[i];
		slot += chunk;
		sourceOffset += chunk;
	}
}

private bool ensureIndexSlot(ref IndexList indices, ComponentId componentId) @trusted {
	immutable oldSize = indices.size;
	if (oldSize > componentId) return true;
	if (indices.growToSize(componentId + 1) is null) return false;
	foreach (i; oldSize .. componentId + 1)
		indices[i] = Storage.absent;

	assert(indices.size == componentId + 1, "index list grown to wrong size");
	return true;
}

// Keeps both owners' index entries naming their components, but leaves `holes` stale for the caller to rebuild.
private void swapSlots(ref Storage self, ComponentId componentId, IndexTable indexTable, size_t first, size_t second) @trusted {
	assert(first < self.slotOwners.size, "first swapped slot past storage");
	assert(second < self.slotOwners.size, "second swapped slot past storage");

	if (first == second) return;
	touch(self);
	self.elements.swap(first, second);
	immutable firstOwner = self.slotOwners[first];
	self.slotOwners[first] = self.slotOwners[second];
	self.slotOwners[second] = firstOwner;
	if (self.slotOwners[first] != invalidEntity) indexTable[self.slotOwners[first]][componentId] = cast(uint) first;
	if (self.slotOwners[second] != invalidEntity) indexTable[self.slotOwners[second]][componentId] = cast(uint) second;
}

private void settleHoles(ref Storage self) @trusted {
	while (self.slotOwners.size > 0 && *self.slotOwners.back == invalidEntity) {
		cast(void) self.slotOwners.removeLast();
		self.elements.removeLast();
	}
	self.holes.clear();
	foreach (slot; 0 .. self.slotOwners.size)
		if (self.slotOwners[slot] == invalidEntity)
			cast(void) self.holes.pushBack(cast(uint) slot); // a hole it misses is only left unreused

	assert(self.slotOwners.size == 0 || *self.slotOwners.back != invalidEntity, "storage ends in hole after settling");
	assert(holeCount(self) + self.live <= self.slotOwners.size, "holes and live components overlap");
}

private bool monotonicLess(const(void)* left, EntityId leftOwner, const(void)* right, EntityId rightOwner) {
	return leftOwner < rightOwner;
}

private bool sortSlots(ref Storage self, ComponentId componentId, ref IndexTable indexTable, scope bool delegate(size_t, size_t) @nogc nothrow liveLess) @trusted {
	assert(validateInvariants(self), "storage invariants violated before sort");

	immutable slots = slotCount(self);
	if (slots == 0) return true;
	auto order = cast(size_t*) fp.pointer.allocator(null, slots * size_t.sizeof);
	if (order is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(order, 0);
	foreach (i; 0 .. slots) order[i] = i;
	assert(slots < fp.pointer.allocationRefused, "slot index could be read as sentinel");

	// Holes sort last, so `settleHoles` trims every one of them.
	bool sortsBefore(size_t left, size_t right) @nogc nothrow {
		immutable leftIsHole = self.slotOwners[left] == invalidEntity, rightIsHole = self.slotOwners[right] == invalidEntity;
		if (leftIsHole || rightIsHole) return !leftIsHole && rightIsHole;
		return liveLess(left, right);
	}
	std.algorithm.sorting.sort!sortsBefore(order[0 .. slots]);

	foreach (i; 1 .. slots) assert(!sortsBefore(order[i], order[i - 1]), "slots sorted out of order");
	return reorder(self, componentId, indexTable, order[0 .. slots]);
}


version(unittest) {
	// An index table for entities `0 .. n`, each with an empty index list.
	private IndexTable makeIndices(size_t count) @trusted {
		IndexTable indices;
		assert(fp.dynarray.growToSize(indices, count) !is null, "index table allocated");
		return indices;
	}
	private bool ownersAre(const ref Storage storage, const(EntityId)[] expected...) {
		return slotOwnersOf(storage) == expected;
	}
}

@system unittest {
	// generation: every add, remove, access for writing, sort and relabel advances it; a read does not.
	immutable id = ecrs.registry.componentId!long();
	Storage storage = create(long.sizeof);
	scope(exit) free(storage);
	auto indices = makeIndices(3);
	scope(exit) fp.dynarray.free(indices);

	// A storage that does not exist yet reads as generation 0, so the first change advances it without an observation.
	assert(generation(storage) == 0, "storage generation stayed unchanged");
	Storage unread = create(long.sizeof);
	scope(exit) free(unread);
	auto unreadIndices = makeIndices(2);
	scope(exit) fp.dynarray.free(unreadIndices);
	*add!long(unread, unreadIndices, 1) = 1;
	assert(generation(unread) > 0, "storage generation advanced after mutation");

	auto before = generation(storage);
	*add!long(storage, indices, 1) = 5;
	*add!long(storage, indices, 2) = 4;
	assert(generation(storage) > before, "storage generation advanced after mutation");

	before = generation(storage);
	const(Storage)* constStorage = &storage;
	assert(get!long(*constStorage, 0) == 5, "a const storage reads the component");
	assert(generation(storage) == before, "storage generation stayed unchanged");
	getForWriting!long(storage, 0) = 6;
	assert(generation(storage) > before, "storage generation advanced after mutation");

	// Writes nobody observed in between share one step, and the next write after an observation advances it again.
	before = generation(storage);
	getForWriting!long(storage, 0) = 7;
	getForWriting!long(storage, 1) = 3;
	immutable afterTwo = generation(storage);
	assert(afterTwo == before + 1, "unobserved writes share one generation step");
	getForWriting!long(storage, 0) = 8;
	assert(generation(storage) == afterTwo + 1, "storage generation stayed unchanged");
	assert(generation(storage) == generation(storage), "storage generation stayed unchanged");

	before = generation(storage);
	assert(sortByValue!long(storage, indices), "storage sorted by value");
	assert(generation(storage) > before, "storage generation advanced after mutation");

	before = generation(storage);
	immutable EntityId[3] remap = [0, 1, 2]; // the identity, since relabel leaves the index lists for the caller to rewrite
	relabel(storage, remap[]);
	assert(generation(storage) > before, "storage generation advanced after mutation");

	before = generation(storage);
	assert(remove(storage, id, indices, 1), "component removed from storage"); // sorting moved entity 1, the larger value, to slot 1, the last
	assert(generation(storage) > before, "storage generation advanced after mutation");
}

@system unittest {
	// add and remove: the last slot pops, any other becomes a hole, and the next add fills the hole before growing.
	struct Size { float width = 0, height = 0; }
	immutable id = ecrs.registry.componentId!Size();

	Storage storage = create(Size.sizeof);
	scope(exit) free(storage);
	auto indices = makeIndices(5);
	scope(exit) fp.dynarray.free(indices);

	assert(empty(storage), "storage is empty");
	foreach (entity; 1 .. 5)
		*add!Size(storage, indices, cast(EntityId) entity) = Size(entity, entity);
	assert(slotCount(storage) == 4, "four adds fill four slots");
	assert(liveCount(storage) == 4, "four adds make four live components");
	assert(owner(storage, 1) == 2, "slot 1 belongs to entity 2");
	assert(ownersAre(storage, 1, 2, 3, 4), "slots follow the order of the adds");

	assert(remove(storage, id, indices, 4), "component removed from storage"); // last slot: popped
	assert(slotCount(storage) == 3, "removing the last slot pops it");
	assert(remove(storage, id, indices, 2), "component removed from storage"); // middle slot: a hole
	assert(slotCount(storage) == 3, "removing a middle slot keeps the slot count");
	assert(liveCount(storage) == 2, "removing a middle slot drops one live component");
	assert(ownersAre(storage, 1, invalidEntity, 3), "the removed middle slot is a hole");
	assert(*cast(const(Size)*) get(storage, 1) == Size(0, 0), "a hole is zeroed");
	assert(!remove(storage, id, indices, 2), "removing absent component returns false");
	assert(!remove(storage, id, indices, 99), "removing absent component returns false");

	*add!Size(storage, indices, 4) = Size(9, 9);
	assert(indices[4][id] == 1, "the next add fills the hole");
	assert(slotCount(storage) == 3, "filling the hole does not grow the storage");
	assert(liveCount(storage) == 3, "filling the hole adds a live component");
	assert(get!Size(storage, indices[3][id]) == Size(3, 3), "other components keep their values");

	const(Storage)* constStorage = &storage;
	assert(get!Size(*constStorage, indices[4][id]) == Size(9, 9), "a const storage reads the filled hole");
}

@system unittest {
	// Neither growth nor removal of other components moves a live one.
	immutable id = ecrs.registry.componentId!int();
	Storage storage = create(int.sizeof);
	scope(exit) free(storage);
	auto indices = makeIndices(5001);
	scope(exit) fp.dynarray.free(indices);

	int* first = add!int(storage, indices, 1);
	*first = 42;
	foreach (entity; 2 .. 5001)
		*add!int(storage, indices, cast(EntityId) entity) = entity;
	foreach (entity; 2 .. 2500)
		assert(remove(storage, id, indices, cast(EntityId) entity), "component removed from storage");
	assert(&get!int(storage, indices[1][id]) is first, "growth and removals did not move the first component");
	assert(*first == 42, "the first component keeps its value");
	assert(get!int(storage, indices[4000][id]) == 4000, "a later component keeps its value");
}

@system unittest {
	// A failed allocation leaves the storage as it was, and an untracked hole still counts as empty.
	static import fp.testing;
	immutable id = ecrs.registry.componentId!int();
	Storage storage = create(int.sizeof);
	scope(exit) free(storage);
	auto indices = makeIndices(4);
	scope(exit) fp.dynarray.free(indices);

	foreach (allowed; 0 .. 16) {
		auto previous = fp.testing.limitAllocations(allowed);
		immutable added = add(storage, id, indices, 1) !is null;
		fp.testing.restoreAllocator(previous);
		if (added) break;
		assert(slotCount(storage) == 0, "a refused add leaves no slot");
		assert(liveCount(storage) == 0, "a refused add leaves no live component");
	}
	assert(liveCount(storage) == 1, "the add within budget made one live component");
	*add!int(storage, indices, 2) = 2;
	*add!int(storage, indices, 3) = 3;

	auto previous = fp.testing.limitAllocations(0);
	assert(remove(storage, id, indices, 1), "component removed from storage");
	immutable size_t[3] order = [2, 1, 0];
	assert(!reorder(storage, id, indices, order[]), "storage reorder failed under refusal");
	fp.testing.restoreAllocator(previous);
	assert(liveCount(storage) == 2, "a refused reorder keeps the live count");
	assert(ownersAre(storage, invalidEntity, 2, 3), "a refused reorder keeps the slots");

	assert(reorder(storage, id, indices, order[]), "storage slots reordered");
	assert(ownersAre(storage, 3, 2), "settling the holes trims them");
}

@system unittest {
	// Sorting moves holes to the end and trims them, and leaves every entity's index naming its own value.
	immutable id = ecrs.registry.componentId!int();
	Storage storage = create(int.sizeof);
	scope(exit) free(storage);
	auto indices = makeIndices(6);
	scope(exit) fp.dynarray.free(indices);

	immutable int[6] value = [0, 30, 10, 40, 20, 50];
	foreach (entity; 1 .. 6)
		*add!int(storage, indices, cast(EntityId) entity) = value[entity];
	assert(remove(storage, id, indices, 3), "component removed from storage");
	assert(remove(storage, id, indices, 1), "component removed from storage");
	assert(liveCount(storage) == 3, "two removals leave three live components");

	assert(sortByValue!int(storage, indices), "storage sorted by value");
	assert(slotCount(storage) == 3, "sorting trims the holes");
	assert(get!int(storage, 0) == 10, "the smallest value sorts first");
	assert(get!int(storage, 1) == 20, "the middle value sorts second");
	assert(get!int(storage, 2) == 50, "the largest value sorts last");
	assert(ownersAre(storage, 2, 4, 5), "owners move with their values");
	assert(get!int(storage, indices[4][id]) == 20, "an entity's index names its own value after sorting");

	*add!int(storage, indices, 1) = 1;
	assert(indices[1][id] == 3, "an add after sorting appends past the trimmed holes");
}

@system unittest {
	// sortByOwner sorts past a hole left by a removal.
	immutable id = ecrs.registry.componentId!short();
	Storage storage = create(short.sizeof);
	scope(exit) free(storage);
	auto indices = makeIndices(6);
	scope(exit) fp.dynarray.free(indices);

	foreach_reverse (entity; 1 .. 6)
		*add!short(storage, indices, cast(EntityId) entity) = cast(short)(entity * 10);
	assert(remove(storage, id, indices, 3), "component removed from storage");

	assert(sortByOwner(storage, id, indices), "storage sorted by owner");
	assert(ownersAre(storage, 1, 2, 4, 5), "sortByOwner puts the slots in entity order past the hole");
	assert(get!short(storage, indices[1][id]) == 10, "entity 1's index names its own value");
	assert(get!short(storage, indices[5][id]) == 50, "entity 5's index names its own value");
}

@system unittest {
	// reorder with a hole that ends up in the middle rebuilds the hole list, so the next add lands in it.
	immutable id = ecrs.registry.componentId!int();
	Storage storage = create(int.sizeof);
	scope(exit) free(storage);
	auto indices = makeIndices(4);
	scope(exit) fp.dynarray.free(indices);

	foreach (entity; 1 .. 4)
		*add!int(storage, indices, cast(EntityId) entity) = entity;
	assert(remove(storage, id, indices, 1), "component removed from storage");

	immutable size_t[3] order = [1, 0, 2];
	assert(reorder!int(storage, indices, order[]), "storage slots reordered");
	assert(ownersAre(storage, 2, invalidEntity, 3), "the reorder moved the hole to the middle");
	assert(indices[2][id] == 0, "entity 2's index follows its slot");
	assert(indices[3][id] == 2, "entity 3's index follows its slot");

	*add!int(storage, indices, 1) = 7;
	assert(indices[1][id] == 1, "the next add lands in the middle hole");
}

@system unittest {
	// Lifetimes end exactly once per component: on removal, or at free for whatever is still live, never again on a hole.
	static struct Owned {
		int value;
		__gshared int finalized;
		void finalize() @nogc nothrow {
			if (value != 0) ++finalized;
			value = 0;
		}
	}
	immutable id = ecrs.registry.componentId!Owned();
	Owned.finalized = 0;

	auto indices = makeIndices(4);
	scope(exit) fp.dynarray.free(indices);
	Storage storage = create(Owned.sizeof, ecrs.registry.hooksOf(id).finalizer);

	foreach (entity; 1 .. 4)
		add!Owned(storage, indices, cast(EntityId) entity).value = entity;
	assert(remove(storage, id, indices, 1), "component removed from storage");
	assert(Owned.finalized == 1, "removal ends the component's lifetime");
	assert(remove(storage, id, indices, 3), "component removed from storage");
	assert(Owned.finalized == 2, "a second removal ends one more lifetime");
	free(storage);
	assert(Owned.finalized == 3, "free ends only the live component's lifetime");
}

@system unittest {
	// relabel rewrites owners and, through the remap hook, the ids components hold; holes are untouched.
	static struct Link {
		EntityId target;
		static void remapEntities(ref Link self, const(EntityId)[] remap) @nogc nothrow {
			if (self.target < remap.length) self.target = remap[self.target];
		}
	}
	immutable id = ecrs.registry.componentId!Link();
	auto indices = makeIndices(4);
	scope(exit) fp.dynarray.free(indices);
	Storage storage = create(Link.sizeof, null, ecrs.registry.hooksOf(id).remapFunction);
	scope(exit) free(storage);

	add!Link(storage, indices, 1).target = 2;
	add!Link(storage, indices, 2).target = 3;
	add!Link(storage, indices, 3).target = 1;
	assert(remove(storage, id, indices, 2), "component removed from storage");

	immutable EntityId[4] remap = [0, 3, 1, 2];
	relabel(storage, remap[]);
	assert(ownersAre(storage, 3, invalidEntity, 2), "relabel rewrites owners and leaves the hole");
	assert(get!Link(storage, 0).target == 1, "the remap hook rewrote the first held id");
	assert(get!Link(storage, 2).target == 3, "the remap hook rewrote the last held id");
}

@system unittest {
	// addBatch crosses page boundaries, reuses existing holes, and leaves storage untouched on allocation refusal.
	static import fp.testing;
	immutable id = ecrs.registry.componentId!ulong();
	enum size_t batchSize = 600;
	auto indices = makeIndices(batchSize + 10);
	scope(exit) fp.dynarray.free(indices);
	Storage storage = create(ulong.sizeof);
	scope(exit) free(storage);

	// Empty batch is a harmless no-op.
	assert(addBatch!ulong(storage, indices, 1, null), "empty batch succeeds");
	assert(empty(storage), "empty batch leaves storage empty");

	// Seed 3 slots and knock out a hole in the middle so addBatch exercises both hole reuse and multi-page tail growth.
	*add!ulong(storage, indices, 1) = 11;
	*add!ulong(storage, indices, 2) = 22;
	*add!ulong(storage, indices, 3) = 33;
	assert(remove(storage, id, indices, 2), "middle slot removed to create a hole");

	ulong[batchSize] values;
	foreach (i; 0 .. batchSize) values[i] = 1000 + i;
	assert(addBatch!ulong(storage, indices, 4, values[]), "multi-page batch with hole reuse succeeds");
	assert(liveCount(storage) == batchSize + 2, "live count reflects prior entries plus full batch");
	assert(holeCount(storage) == 0, "existing hole was reused first");
	foreach (i; 0 .. batchSize) {
		immutable entity = cast(EntityId)(4 + i);
		immutable slot = indices[entity][id];
		assert(slot != Storage.absent, "every entity in batch received a slot");
		assert(owner(storage, slot) == entity, "slot owner matches batch entity");
		assert(get!ulong(storage, slot) == 1000 + i, "slot value matches batch input");
	}

	// Allocation refusal during index growth or backing growth leaves storage invariants and live count unchanged.
	immutable liveBefore = liveCount(storage);
	ulong[2] refused = [7, 8];
	auto previous = fp.testing.limitAllocations(0);
	assert(!addBatch!ulong(storage, indices, cast(EntityId)(4 + batchSize), refused[]), "batch fails cleanly when index growth is refused");
	fp.testing.restoreAllocator(previous);
	assert(liveCount(storage) == liveBefore, "refused batch leaves live count unchanged");

	// Pre-ensure index slots so refusal hits backing growth directly.
	auto tailIndices = makeIndices(2000);
	scope(exit) fp.dynarray.free(tailIndices);
	Storage growStorage = create(ulong.sizeof);
	scope(exit) free(growStorage);
	foreach (entity; 1 .. 600) assert(ensureIndexSlot(tailIndices[entity], id), "index pre-sized");
	previous = fp.testing.limitAllocations(0);
	assert(!addBatch!ulong(growStorage, tailIndices, 1, values[]), "batch fails cleanly when slotOwners reserve is refused");
	fp.testing.restoreAllocator(previous);
	assert(empty(growStorage), "refused slotOwners leaves storage empty");
	previous = fp.testing.limitAllocations(1);
	assert(!addBatch!ulong(growStorage, tailIndices, 1, values[]), "batch fails cleanly when PagedArray grow is refused");
	fp.testing.restoreAllocator(previous);
	assert(empty(growStorage), "refused PagedArray grow leaves storage empty");
}
