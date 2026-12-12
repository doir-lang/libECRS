/// Binary serialization for a `Context`: `serialize` saves the entity table, freelist, and all serializable components into a byte buffer, and `deserialize` restores them into a fresh `Context`.
/// For partial module/subgraph caching, `serializeSubgraph` encodes an entity subset with canonical local ids and an external-reference table, and `deserializeInto` splices it into an existing (possibly non-empty) `Context` with full entity-id remapping and atomic rollback on error.
///
/// Whole-context `serialize`/`deserialize` preserves entity ids (including freed ones) identically; `serializeSubgraph`/`deserializeInto` remaps every entity-holding component through its registered `visitEntities` and `remapEntities` hooks.
/// Plain-data components are copied as raw bytes; types with custom `serialize`/`deserialize` hooks (such as dynamic relations) use those hooks instead; opaque types containing pointers without custom hooks are skipped.
/// Components are matched by their registered name, so register all saved types (e.g. via `ecrs.registry.register`) before calling `deserialize` or `deserializeInto`.
/// The format uses native endianness and struct layout; a binary from another endianness fails the native-endian version check.
module ecrs.serialization;

static import ecrs.context;
import ecrs.context : addComponent, addEntity, beginTransaction, commitTransaction, entityCount, findComponent, getStorage, hasComponent, inTransaction, removeComponent, removeEntity, rollbackTransaction, storageCount, validateInvariants;
static import ecrs.registry;
public import ecrs.registry : EntityId, invalidEntity;
static import ecrs.storage;
import ecrs.storage : empty, get, liveCount, owner, slotCount;
static import fp.dynarray;
import fp.dynarray : clear, concatenate, pushBack, reserveAtLeast, size, slice, valid;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// How `deserializeInto` handles a component that already exists on a prebound target entity.
enum SpliceConflict : ubyte {
	replace, /// Remove the existing component and write the incoming one.
	keepExisting, /// Validate and skip the incoming component, keeping the existing one intact.
	reject, /// Fail the splice and roll back all changes.
}

/// Output of `serializeSubgraph`: relocatable subgraph bytes plus the external entity ids referenced from inside the subgraph, in slot order.
/// Release with `free`.
struct SerializedSubgraph {
	fp.dynarray.DynamicArray!ubyte bytes; /// Relocatable subgraph bytes for `deserializeInto`; owned.
	fp.dynarray.DynamicArray!EntityId externals; /// Distinct live entities outside the serialized set referenced by serialized components; owned.
}

/// Output of `deserializeInto`: target entity ids assigned to each local entity of the spliced subgraph, in original `entities` order.
/// Release with `free`.
struct SplicedSubgraph {
	fp.dynarray.DynamicArray!EntityId entities; /// Target entity id for each local index `0 .. localCount - 1`; owned.
}


// --- public API --------------------------------------------------------------

/// Releases the buffers owned by `subgraph` and resets it to `SerializedSubgraph.init`.
///
/// Params:
///   subgraph = Subgraph encoding to release.
///
/// Examples:
/// ---
/// SerializedSubgraph subgraph;
/// free(subgraph);
/// assert(subgraph.bytes.isNull);
/// ---
void free(ref SerializedSubgraph subgraph) {
	assert(validateInvariants(subgraph), "subgraph invariants violated before free");

	fp.dynarray.free(subgraph.bytes);
	fp.dynarray.free(subgraph.externals);
	subgraph = SerializedSubgraph.init;
}

/// Releases the entity map owned by `spliced` and resets it to `SplicedSubgraph.init`.
///
/// Params:
///   spliced = Splice result to release.
///
/// Examples:
/// ---
/// SplicedSubgraph spliced;
/// free(spliced);
/// assert(spliced.entities.isNull);
/// ---
void free(ref SplicedSubgraph spliced) {
	assert(validateInvariants(spliced), "spliced invariants violated before free");

	fp.dynarray.free(spliced.entities);
	spliced = SplicedSubgraph.init;
}

/// Serializes `self` (its entity table, freelist, and all non-opaque or custom-encoded components) into a newly allocated byte array.
/// Release the returned buffer with `fp.dynarray.free`.
/// Opaque components that do not provide custom serialization hooks are omitted.
///
/// Returns an empty `Nullable` if allocation fails.
///
/// Params:
///   self = Context to serialize.
///
/// Returns: Serialized byte buffer, or an empty `Nullable` if allocation failed.
///
/// Examples:
/// ---
/// static struct Health { int points; }
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.context.addComponent!Health(context, ecrs.context.addEntity(context)).points = 3;
/// auto encoded = serialize(context);
/// assert(!encoded.isNull);
/// auto bytes = encoded.get;
/// fp.dynarray.free(bytes);
/// ---
std.typecons.Nullable!(fp.dynarray.DynamicArray!ubyte) serialize(const ref ecrs.context.Context self) @trusted {
	assert(!self.inTransaction, "serializing in the middle of transaction");

	fp.dynarray.DynamicArray!ubyte out_;
	if (writeContext(out_, self)) return std.typecons.Nullable!(fp.dynarray.DynamicArray!ubyte)(out_);
	fp.dynarray.free(out_);
	return std.typecons.Nullable!(fp.dynarray.DynamicArray!ubyte).init;
}

/// Restores a context saved by `serialize` into `self` (which must be a freshly created `Context`), preserving all entity ids and freed slots.
/// Every saved component type must already be registered with the same name, size, and encoding hooks; call `ecrs.registry.register` beforehand if needed.
///
/// Returns `false` if `data` is malformed, references an unregistered or incompatible component type, or allocation fails, resetting `self` back to a fresh empty context.
///
/// Params:
///   self = Fresh context to populate from `data`.
///   data = Serialized bytes produced by `serialize`.
///
/// Returns: True on success, or false if `data` is malformed or allocation failed.
///
/// Examples:
/// ---
/// static struct Health { int points; }
/// ecrs.context.Context saved = ecrs.context.create();
/// scope(exit) ecrs.context.free(saved);
/// EntityId entity = ecrs.context.addEntity(saved);
/// ecrs.context.addComponent!Health(saved, entity).points = 3;
/// auto bytes = serialize(saved).get;
/// scope(exit) fp.dynarray.free(bytes);
///
/// ecrs.context.Context loaded = ecrs.context.create();
/// scope(exit) ecrs.context.free(loaded);
/// assert(deserialize(loaded, fp.dynarray.slice(bytes)));
/// assert(ecrs.context.getComponent!Health(loaded, entity).points == 3);
/// ---
bool deserialize(ref ecrs.context.Context self, const(ubyte)[] data) {
	assert(self.indexTable.size <= 1, "deserialize needs a fresh context");
	assert(self.freelist.size == 0, "deserialize context has freed entities");

	if (readContext(self, data)) {
		assert(self.validateInvariants, "decoded store violates invariants");
		return true;
	}
	ecrs.context.free(self);
	self = ecrs.context.create();

	assert(self.entityCount <= 1, "refused decode left entities");
	return false;
}

/// Serializes only the live entities listed in `entities` (and their serializable components not listed in `excludeComponents`) into a canonical relocatable subgraph.
/// Local entities receive dense ids `1 .. entities.length` in the order given; any live entity outside `entities` referenced by an included component is recorded once in `SerializedSubgraph.externals` (in deterministic component-name and entity order) and encoded as `entities.length + 1 + externalIndex`.
/// Component sections are sorted by registered component name so identical subgraphs produce identical bytes regardless of registration order or host entity ids.
/// Release the returned result with `free`.
///
/// Returns an empty `Nullable` if any id in `entities` is invalid/freed/duplicated, an included component implements `remapEntities` without `visitEntities`, or allocation fails.
///
/// Params:
///   self = Context containing the subgraph entities.
///   entities = Distinct live entities to include in the subgraph, in canonical local order.
///   excludeComponents = Optional component ids omitted from the subgraph.
///
/// Returns: Encoded subgraph and its external entity table, or an empty `Nullable` on invalid input or allocation failure.
///
/// Examples:
/// ---
/// static import ecrs.relation;
/// static struct Tag { int value; }
/// alias Link = ecrs.relation.Relation!1;
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// EntityId external = ecrs.context.addEntity(context);
/// EntityId node = ecrs.context.addEntity(context);
/// ecrs.context.addComponent!Tag(context, node).value = 9;
/// ecrs.context.addComponent!Link(context, node).related[0] = external;
/// immutable EntityId[1] subset = [node];
/// auto encoded = serializeSubgraph(context, subset[]);
/// assert(!encoded.isNull);
/// auto subgraph = encoded.get;
/// scope(exit) free(subgraph);
/// assert(fp.dynarray.size(subgraph.externals) == 1);
/// assert(subgraph.externals[0] == external);
/// ---
std.typecons.Nullable!SerializedSubgraph serializeSubgraph(const ref ecrs.context.Context self, const(EntityId)[] entities, const(ecrs.registry.ComponentId)[] excludeComponents = null) @trusted {
	assert(!self.inTransaction, "serializing subgraph in the middle of transaction");
	assert(self.validateInvariants, "context violates invariants before serializeSubgraph");

	SerializedSubgraph out_;
	if (writeSubgraph(out_, self, entities, excludeComponents)) {
		assert(validateInvariants(out_), "encoded subgraph violates invariants");
		return std.typecons.Nullable!SerializedSubgraph(out_);
	}
	free(out_);
	return std.typecons.Nullable!SerializedSubgraph.init;
}

/// Splices a subgraph encoded by `serializeSubgraph` into an existing (possibly non-empty) `Context` `self`, remapping all entity references atomically.
/// For each local index `i` (`0 .. localCount - 1`), if `i < preboundSlots.length` and `preboundSlots[i] != invalidEntity`, that existing live entity in `self` is reused; otherwise a fresh entity is allocated in `self`.
/// Each external slot `j` (`0 .. externalCount - 1`) is remapped to `externalBindings[j]` (`externalBindings.length` must match `externalCount`).
/// When a prebound entity already owns an incoming component, `onConflict` selects whether to replace it, keep it, or reject the splice.
/// Release the returned `SplicedSubgraph` with `free`.
///
/// Returns an empty `Nullable` if `data` is malformed, bindings or prebound slots are invalid, a conflict is rejected, or allocation fails, rolling back every change so `self` stays unchanged and invariant-valid.
///
/// Params:
///   self = Target context to splice into (must not have an open transaction).
///   data = Subgraph bytes produced by `serializeSubgraph`.
///   externalBindings = Target entity ids bound to each external reference slot in `data`.
///   preboundSlots = Optional existing target entities to reuse for local indices (or `invalidEntity` to allocate fresh).
///   onConflict = Policy when a prebound entity already has an incoming component.
///
/// Returns: Mapped target entity ids for each local entity, or an empty `Nullable` on error or allocation failure.
///
/// Examples:
/// ---
/// static import ecrs.relation;
/// static struct Tag { int value; }
/// alias Link = ecrs.relation.Relation!1;
/// ecrs.context.Context source = ecrs.context.create();
/// scope(exit) ecrs.context.free(source);
/// EntityId external = ecrs.context.addEntity(source);
/// EntityId node = ecrs.context.addEntity(source);
/// ecrs.context.addComponent!Tag(source, node).value = 42;
/// ecrs.context.addComponent!Link(source, node).related[0] = external;
/// immutable EntityId[1] subset = [node];
/// auto subgraph = serializeSubgraph(source, subset[]).get;
/// scope(exit) free(subgraph);
///
/// ecrs.context.Context target = ecrs.context.create();
/// scope(exit) ecrs.context.free(target);
/// EntityId hostExternal = ecrs.context.addEntity(target);
/// immutable EntityId[1] bindings = [hostExternal];
/// auto spliced = deserializeInto(target, fp.dynarray.slice(subgraph.bytes), bindings[]).get;
/// scope(exit) free(spliced);
/// assert(ecrs.context.getComponent!Tag(target, spliced.entities[0]).value == 42);
/// assert(ecrs.context.getComponent!Link(target, spliced.entities[0]).related[0] == hostExternal);
/// ---
std.typecons.Nullable!SplicedSubgraph deserializeInto(ref ecrs.context.Context self, const(ubyte)[] data, const(EntityId)[] externalBindings = null, const(EntityId)[] preboundSlots = null, SpliceConflict onConflict = SpliceConflict.replace) @trusted {
	assert(!self.inTransaction, "splicing subgraph in the middle of transaction");
	assert(self.validateInvariants, "context violates invariants before deserializeInto");

	SplicedSubgraph out_;
	if (spliceSubgraph(self, out_, data, externalBindings, preboundSlots, onConflict)) {
		assert(self.validateInvariants, "spliced context violates invariants");
		assert(validateInvariants(out_), "spliced result violates invariants");
		return std.typecons.Nullable!SplicedSubgraph(out_);
	}
	free(out_);
	assert(self.validateInvariants, "rolled back context violates invariants");
	return std.typecons.Nullable!SplicedSubgraph.init;
}

/// Checks structural invariants of `subgraph`.
///
/// Params:
///   subgraph = Subgraph encoding to inspect.
///
/// Returns: True when `subgraph`'s dynamic arrays are valid and no external id is `invalidEntity`.
///
/// Examples:
/// ---
/// SerializedSubgraph empty;
/// assert(validateInvariants(empty));
/// ---
bool validateInvariants(ref const SerializedSubgraph subgraph) {
	if (!subgraph.bytes.isNull && !subgraph.bytes.valid) return false;
	if (!subgraph.externals.isNull && !subgraph.externals.valid) return false;
	foreach (entity; subgraph.externals.slice)
		if (entity == invalidEntity) return false;
	return true;
}

/// Checks structural invariants of `spliced`.
///
/// Params:
///   spliced = Splice result to inspect.
///
/// Returns: True when `spliced.entities` is valid and contains no `invalidEntity`.
///
/// Examples:
/// ---
/// SplicedSubgraph empty;
/// assert(validateInvariants(empty));
/// ---
bool validateInvariants(ref const SplicedSubgraph spliced) {
	if (!spliced.entities.isNull && !spliced.entities.valid) return false;
	foreach (entity; spliced.entities.slice)
		if (entity == invalidEntity) return false;
	return true;
}


// --- helpers -----------------------------------------------------------------

// Layout: magic, version, entity table size, freelist, then sections of (name, size, encoded, count, records).
private immutable char[4] magic = "ECRS";
// Subgraph layout: magic, version, localCount, externalCount, sectionCount, then sorted sections of (name, size, encoded, count, records).
private immutable char[4] subgraphMagic = "ECSG";
private enum uint formatVersion = 2;
// Non-palindromic native-endian version rejects binaries from the opposite endianness with zero extra header bytes.
static assert(((formatVersion >> 24) | ((formatVersion >> 8) & 0x0000_FF00u) | ((formatVersion << 8) & 0x00FF_0000u) | (formatVersion << 24)) != formatVersion, "formatVersion must not be byte-order symmetric");
private enum size_t maxEntities = 1 << 24;

// wrapper: views a value as the bytes the encoding writes
private bool put(ref fp.dynarray.DynamicArray!ubyte out_, const(void)[] bytes) @trusted {
	immutable before = out_.size;
	immutable written = out_.concatenate(cast(const(ubyte)[]) bytes);

	assert(out_.size == before + (written ? bytes.length : 0), "wrote wrong number of bytes");
	return written;
}

// wrapper: views a value as the bytes the encoding writes
private bool putValue(T)(ref fp.dynarray.DynamicArray!ubyte out_, T value) @trusted {
	return put(out_, (&value)[0 .. 1]);
}

private bool serializable(const ref ecrs.context.Context self, ecrs.registry.ComponentId componentId) {
	auto storage = self.getStorage(componentId);
	if (storage is null || (*storage).empty) return false;
	immutable hooks = ecrs.registry.hooksOf(componentId);
	return !hooks.opaque || hooks.serializeFunction !is null;
}

private bool writeSection(ref fp.dynarray.DynamicArray!ubyte out_, const ref ecrs.storage.Storage storage, ecrs.registry.ComponentId componentId) @trusted {
	immutable encode = ecrs.registry.hooksOf(componentId).serializeFunction;
	auto name = ecrs.registry.nameOf(componentId);
	assert(name !is null, "serializing component registry has forgotten");
	auto named = name[0 .. fp.string.sliceTerminated(name).length + 1];
	if (!putValue(out_, cast(ulong) named.length) || !put(out_, named)) return false;
	if (!putValue(out_, cast(ulong) storage.elementSize) || !putValue(out_, cast(ubyte)(encode !is null))) return false;
	immutable live = storage.liveCount;
	if (!putValue(out_, cast(ulong) live)) return false;
	if (encode is null && live > 0) {
		immutable needed = out_.size + live * (EntityId.sizeof + storage.elementSize);
		if (out_.reserveAtLeast(needed) is null) return false;
	}
	size_t written = 0;
	foreach (slot; 0 .. storage.slotCount) {
		immutable slotOwner = storage.owner(slot);
		if (slotOwner == invalidEntity) continue;
		auto element = storage.get(slot);
		if (!putValue(out_, slotOwner)) return false;
		if (encode !is null ? !encode(element, out_) : !put(out_, element[0 .. storage.elementSize])) return false;
		++written;
	}

	assert(written == storage.liveCount, "section count disagrees with components");
	return true;
}

private bool writeContext(ref fp.dynarray.DynamicArray!ubyte out_, const ref ecrs.context.Context self) @trusted {
	if (!put(out_, magic[]) || !putValue(out_, formatVersion)) return false;
	if (!putValue(out_, cast(ulong) self.indexTable.size)) return false;
	immutable freed = self.freelist.size;
	if (!putValue(out_, cast(ulong) freed)) return false;
	foreach (i; 0 .. freed)
		if (!putValue(out_, cast(ulong) self.freelist[i])) return false;

	ulong sections = 0;
	foreach (id; 0 .. self.storageCount)
		if (serializable(self, id)) ++sections;
	if (!putValue(out_, sections)) return false;
	assert(sections <= self.storageCount, "more sections than storages");
	foreach (id; 0 .. self.storageCount)
		if (serializable(self, id) && !writeSection(out_, *self.getStorage(id), id)) return false;

	assert(out_.size >= magic.length + formatVersion.sizeof + 3 * ulong.sizeof, "encoding shorter than header");
	return true;
}

private bool take(ref const(ubyte)[] data, void* destination, size_t count) @trusted {
	assert(destination !is null || count == 0, "taking bytes into null");

	if (data.length < count) return false;
	immutable before = data.length;
	fp.lifecycle.copy((cast(ubyte*) destination)[0 .. count], data[0 .. count]);
	data = data[count .. $];

	assert(data.length == before - count, "took wrong number of bytes");
	return true;
}

private bool readSection(ref ecrs.context.Context self, ref const(ubyte)[] data) @trusted {
	ulong nameSize, elementSize, count;
	ubyte encoded;
	if (!take(data, &nameSize, nameSize.sizeof) || nameSize == 0 || nameSize > data.length) return false;
	auto name = cast(const(char)[]) data[0 .. cast(size_t) nameSize];
	data = data[name.length .. $];
	if (name[$ - 1] != '\0' || fp.string.sliceTerminated(name.ptr).length + 1 != name.length) return false;

	immutable id = ecrs.registry.idOf(name.ptr);
	if (id == fp.pointer.notFound) return false;
	immutable hooks = ecrs.registry.hooksOf(id);
	immutable decode = hooks.deserializeFunction;
	if (!take(data, &elementSize, elementSize.sizeof) || elementSize != ecrs.registry.elementSizeOf(id)) return false;
	if (!take(data, &encoded, encoded.sizeof) || encoded != (decode !is null) || (decode is null && hooks.opaque)) return false;
	if (!take(data, &count, count.sizeof)) return false;
	immutable elementBytes = cast(size_t) elementSize;
	immutable minRecordBytes = decode is null ? EntityId.sizeof + elementBytes : EntityId.sizeof;
	if (count > data.length / minRecordBytes) return false;
	foreach (_; 0 .. count) {
		immutable remaining = data.length;
		EntityId slotOwner;
		if (!take(data, &slotOwner, slotOwner.sizeof) || slotOwner == invalidEntity || slotOwner >= self.indexTable.size) return false;
		if ((decode is null && data.length < elementBytes) || self.hasComponent(slotOwner, id)) return false;
		void* component = self.addComponent(slotOwner, id, elementBytes);
		if (component is null) return false;
		// A failed decode leaves the component safe to finalize, which freeing `self` then does.
		if (decode !is null) {
			if (!decode(component, data)) return false;
		} else
			cast(void) take(data, component, elementBytes); // size checked above
		assert(data.length < remaining, "component read no bytes");
		assert(self.hasComponent(slotOwner, id), "decoded component missing on owner");
	}
	return true;
}

// Removing in saved order rebuilds the freelist exactly, so `addEntity` hands ids out again in the same order.
private bool freeEntities(ref ecrs.context.Context self, const(ubyte)[] freedIds) @trusted {
	if (freedIds.length == 0) return true;
	immutable entityTotal = self.indexTable.size;
	auto freed = cast(bool*) fp.pointer.allocator(null, entityTotal * bool.sizeof);
	if (freed is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(freed, 0);
	freed[0 .. entityTotal] = false;
	while (freedIds.length > 0) {
		ulong entity;
		cast(void) take(freedIds, &entity, entity.sizeof); // the caller sliced whole ids
		if (entity == invalidEntity || entity >= entityTotal || freed[cast(size_t) entity]) return false;
		freed[cast(size_t) entity] = true;
		if (!self.removeEntity(cast(EntityId) entity)) return false;
	}

	assert(self.freelist.size <= entityTotal, "more freed entities than table holds");
	return true;
}

private bool readContext(ref ecrs.context.Context self, const(ubyte)[] data) @trusted {
	char[4] fileMagic;
	uint fileVersion;
	if (!take(data, fileMagic.ptr, magic.length) || fileMagic != magic) return false;
	if (!take(data, &fileVersion, fileVersion.sizeof) || fileVersion != formatVersion) return false;

	ulong entityTableSize, freedCount, sections;
	if (!take(data, &entityTableSize, entityTableSize.sizeof) || entityTableSize == 0 || entityTableSize > maxEntities) return false;
	foreach (_; 1 .. cast(size_t) entityTableSize)
		if (self.addEntity() == invalidEntity) return false;
	assert(self.indexTable.size == entityTableSize, "entity table wrong size");

	// Freed ids are applied after the components, which may only be given to entities that exist.
	if (!take(data, &freedCount, freedCount.sizeof) || freedCount > data.length / ulong.sizeof) return false;
	auto freedIds = data[0 .. cast(size_t) freedCount * ulong.sizeof];
	data = data[freedIds.length .. $];

	if (!take(data, &sections, sections.sizeof) || sections > data.length / (3 * ulong.sizeof + 1)) return false;
	foreach (_; 0 .. sections)
		if (!readSection(self, data)) return false;
	return data.length == 0 && freeEntities(self, freedIds);
}

private struct ExternalCollector {
	EntityId[] oldToEncoded;
	const(bool)[] freed;
	fp.dynarray.DynamicArray!EntityId* externals;
	size_t localCount;
	bool failed;
}

private struct RangeChecker {
	size_t limit;
	bool valid = true;
}

private void collectExternalId(EntityId entity, void* userData) @trusted {
	auto state = cast(ExternalCollector*) userData;
	if (state.failed || entity == invalidEntity || entity >= state.oldToEncoded.length) return;
	if (state.freed.length > 0 && state.freed[entity]) return;
	if (state.oldToEncoded[entity] != EntityId.max) return;
	immutable next = state.localCount + 1 + (*state.externals).size;
	if (next >= EntityId.max || !(*state.externals).pushBack(entity)) {
		state.failed = true;
		return;
	}
	state.oldToEncoded[entity] = cast(EntityId) next;
}

private void checkEntityRange(EntityId entity, void* userData) @trusted {
	auto state = cast(RangeChecker*) userData;
	if (entity >= state.limit) state.valid = false;
}

private bool isExcluded(ecrs.registry.ComponentId id, const(ecrs.registry.ComponentId)[] excluded) {
	foreach (item; excluded)
		if (item == id) return true;
	return false;
}

private bool buildFreedMask(const ref ecrs.context.Context self, ref bool* mask) @trusted {
	mask = null;
	if (self.freelist.size == 0) return true;
	immutable total = self.indexTable.size;
	mask = cast(bool*) fp.pointer.allocator(null, total * bool.sizeof);
	if (mask is null) return false;
	mask[0 .. total] = false;
	foreach (i; 0 .. self.freelist.size) mask[self.freelist[i]] = true;
	return true;
}

private bool isLiveIn(const ref ecrs.context.Context self, const(bool)[] freed, EntityId entity) {
	if (entity == invalidEntity || entity >= self.indexTable.size) return false;
	return freed.length == 0 || !freed[entity];
}

private bool collectSubgraphComponents(const ref ecrs.context.Context self, const(EntityId)[] entities, const(ecrs.registry.ComponentId)[] excluded, ref fp.dynarray.DynamicArray!(ecrs.registry.ComponentId) included) @trusted {
	foreach (id; 0 .. self.storageCount) {
		if (isExcluded(id, excluded) || !serializable(self, id)) continue;
		bool any = false;
		foreach (entity; entities)
			if (self.hasComponent(entity, id)) {
				any = true;
				break;
			}
		if (!any) continue;
		immutable hooks = ecrs.registry.hooksOf(id);
		if (hooks.remapFunction !is null && hooks.visitFunction is null) return false;
		if (!included.pushBack(id)) return false;
	}
	auto items = included.slice;
	foreach (i; 1 .. items.length) {
		immutable key = items[i];
		const keyName = fp.string.sliceTerminated(ecrs.registry.nameOf(key));
		size_t j = i;
		while (j > 0 && fp.string.sliceTerminated(ecrs.registry.nameOf(items[j - 1])) > keyName) {
			items[j] = items[j - 1];
			--j;
		}
		items[j] = key;
	}
	return true;
}

private bool writeSubgraphRecord(ref fp.dynarray.DynamicArray!ubyte out_, const(void)* element, size_t elementBytes, ecrs.registry.Hooks hooks, const(EntityId)[] oldToEncoded, ubyte[] scratch, ref fp.dynarray.DynamicArray!ubyte encodedScratch) @trusted {
	immutable encode = hooks.serializeFunction;
	if (hooks.remapFunction is null)
		return encode !is null ? encode(element, out_) : put(out_, element[0 .. elementBytes]);
	if (encode is null) {
		fp.lifecycle.copy(scratch[0 .. elementBytes], (cast(const(ubyte)*) element)[0 .. elementBytes]);
		hooks.remapFunction(scratch.ptr, oldToEncoded);
		return put(out_, scratch[0 .. elementBytes]);
	}
	encodedScratch.clear();
	if (!encode(element, encodedScratch)) return false;
	const(ubyte)[] decodedSlice = encodedScratch.slice;
	scratch[0 .. elementBytes] = 0;
	scope(exit) if (hooks.finalizer !is null) hooks.finalizer(scratch[0 .. elementBytes]);
	if (!hooks.deserializeFunction(scratch.ptr, decodedSlice) || decodedSlice.length != 0) return false;
	hooks.remapFunction(scratch.ptr, oldToEncoded);
	return encode(scratch.ptr, out_);
}

private bool writeSubgraphSection(ref fp.dynarray.DynamicArray!ubyte out_, const ref ecrs.context.Context self, const(EntityId)[] entities, ecrs.registry.ComponentId id, const(EntityId)[] oldToEncoded, ref fp.dynarray.DynamicArray!ubyte scratchBuf, ref fp.dynarray.DynamicArray!ubyte encodedScratch) @trusted {
	immutable hooks = ecrs.registry.hooksOf(id);
	auto storage = self.getStorage(id);
	auto name = ecrs.registry.nameOf(id);
	auto named = name[0 .. fp.string.sliceTerminated(name).length + 1];
	ulong count = 0;
	foreach (entity; entities)
		if (self.hasComponent(entity, id)) ++count;
	if (!putValue(out_, cast(ulong) named.length) || !put(out_, named)) return false;
	if (!putValue(out_, cast(ulong) storage.elementSize) || !putValue(out_, cast(ubyte)(hooks.serializeFunction !is null))) return false;
	if (!putValue(out_, count)) return false;
	if (hooks.remapFunction !is null && scratchBuf.size < storage.elementSize) {
		if (fp.dynarray.growToSize(scratchBuf, storage.elementSize) is null) return false;
	}
	auto scratch = scratchBuf.slice;
	foreach (i, entity; entities) {
		auto element = self.findComponent(entity, id, storage.elementSize);
		if (element is null) continue;
		immutable EntityId localOwner = cast(EntityId)(i + 1);
		if (!putValue(out_, localOwner)) return false;
		if (!writeSubgraphRecord(out_, element, storage.elementSize, hooks, oldToEncoded, scratch, encodedScratch)) return false;
	}
	return true;
}

private bool writeSubgraph(ref SerializedSubgraph out_, const ref ecrs.context.Context self, const(EntityId)[] entities, const(ecrs.registry.ComponentId)[] excluded) @trusted {
	if (entities.length > maxEntities) return false;
	immutable total = self.indexTable.size;
	bool* freedPtr = null;
	if (!buildFreedMask(self, freedPtr)) return false;
	scope(exit) if (freedPtr !is null) cast(void) fp.pointer.allocator(freedPtr, 0);
	const(bool)[] freed = freedPtr is null ? null : freedPtr[0 .. total];

	auto oldToEncodedPtr = cast(EntityId*) fp.pointer.allocator(null, total * EntityId.sizeof);
	if (total > 0 && oldToEncodedPtr is null) return false;
	scope(exit) if (oldToEncodedPtr !is null) cast(void) fp.pointer.allocator(oldToEncodedPtr, 0);
	auto oldToEncoded = total == 0 ? null : oldToEncodedPtr[0 .. total];
	foreach (ref entry; oldToEncoded) entry = EntityId.max;
	if (total > 0) oldToEncoded[invalidEntity] = invalidEntity;

	foreach (i, entity; entities) {
		if (!isLiveIn(self, freed, entity) || oldToEncoded[entity] != EntityId.max) return false;
		oldToEncoded[entity] = cast(EntityId)(i + 1);
	}

	fp.dynarray.DynamicArray!(ecrs.registry.ComponentId) included;
	scope(exit) fp.dynarray.free(included);
	if (!collectSubgraphComponents(self, entities, excluded, included)) return false;

	auto collector = ExternalCollector(oldToEncoded, freed, &out_.externals, entities.length, false);
	foreach (id; included.slice) {
		immutable hooks = ecrs.registry.hooksOf(id);
		if (hooks.visitFunction is null) continue;
		immutable elemSize = self.getStorage(id).elementSize;
		foreach (entity; entities) {
			auto element = self.findComponent(entity, id, elemSize);
			if (element !is null) hooks.visitFunction(element, &collectExternalId, &collector);
			if (collector.failed) return false;
		}
	}
	// Map any remaining unreferenced/freed slots to invalidEntity so remap hooks never emit stale host ids.
	foreach (ref entry; oldToEncoded)
		if (entry == EntityId.max) entry = invalidEntity;

	if (!put(out_.bytes, subgraphMagic[]) || !putValue(out_.bytes, formatVersion)) return false;
	if (!putValue(out_.bytes, cast(ulong) entities.length) || !putValue(out_.bytes, cast(ulong) out_.externals.size)) return false;
	if (!putValue(out_.bytes, cast(ulong) included.size)) return false;

	fp.dynarray.DynamicArray!ubyte scratchBuf, encodedScratch;
	scope(exit) fp.dynarray.free(scratchBuf);
	scope(exit) fp.dynarray.free(encodedScratch);
	foreach (id; included.slice)
		if (!writeSubgraphSection(out_.bytes, self, entities, id, oldToEncoded, scratchBuf, encodedScratch)) return false;
	return true;
}

private bool validateSpliceTargets(const ref ecrs.context.Context self, size_t localCount, size_t externalCount, const(EntityId)[] externalBindings, const(EntityId)[] preboundSlots) @trusted {
	if (externalBindings.length != externalCount || preboundSlots.length > localCount) return false;
	bool* freedPtr = null;
	if (!buildFreedMask(self, freedPtr)) return false;
	scope(exit) if (freedPtr !is null) cast(void) fp.pointer.allocator(freedPtr, 0);
	const(bool)[] freed = freedPtr is null ? null : freedPtr[0 .. self.indexTable.size];

	foreach (entity; externalBindings)
		if (entity != invalidEntity && !isLiveIn(self, freed, entity)) return false;
	foreach (i, entity; preboundSlots) {
		if (entity == invalidEntity) continue;
		if (!isLiveIn(self, freed, entity)) return false;
		foreach (earlier; preboundSlots[0 .. i])
			if (earlier == entity) return false;
	}
	return true;
}

private bool skipSubgraphRecord(ref const(ubyte)[] data, size_t elementBytes, ecrs.registry.Hooks hooks, size_t idLimit, ref fp.dynarray.DynamicArray!ubyte scratchBuf) @trusted {
	if (scratchBuf.size < elementBytes && fp.dynarray.growToSize(scratchBuf, elementBytes) is null) return false;
	auto scratch = scratchBuf.slice[0 .. elementBytes];
	scratch[] = 0;
	scope(exit) if (hooks.finalizer !is null) hooks.finalizer(scratch);
	if (hooks.deserializeFunction !is null) {
		if (!hooks.deserializeFunction(scratch.ptr, data)) return false;
	} else {
		if (!take(data, scratch.ptr, elementBytes)) return false;
	}
	if (hooks.visitFunction !is null) {
		auto checker = RangeChecker(idLimit, true);
		hooks.visitFunction(scratch.ptr, &checkEntityRange, &checker);
		if (!checker.valid) return false;
	}
	return true;
}

private struct SectionHeader {
	ecrs.registry.ComponentId id;
	ecrs.registry.Hooks hooks;
	size_t elementBytes;
	ulong count;
}

private bool readSubgraphSectionHeader(ref const(ubyte)[] data, ref SectionHeader header) @trusted {
	ulong nameSize, elementSize, count;
	ubyte encoded;
	if (!take(data, &nameSize, nameSize.sizeof) || nameSize == 0 || nameSize > data.length) return false;
	auto name = cast(const(char)[]) data[0 .. cast(size_t) nameSize];
	data = data[name.length .. $];
	if (name[$ - 1] != '\0' || fp.string.sliceTerminated(name.ptr).length + 1 != name.length) return false;

	immutable id = ecrs.registry.idOf(name.ptr);
	if (id == fp.pointer.notFound) return false;
	immutable hooks = ecrs.registry.hooksOf(id);
	immutable decode = hooks.deserializeFunction;
	if (!take(data, &elementSize, elementSize.sizeof) || elementSize != ecrs.registry.elementSizeOf(id)) return false;
	if (!take(data, &encoded, encoded.sizeof) || encoded != (decode !is null) || (decode is null && hooks.opaque)) return false;
	if (!take(data, &count, count.sizeof)) return false;
	immutable elementBytes = cast(size_t) elementSize;
	immutable minRecordBytes = decode is null ? EntityId.sizeof + elementBytes : EntityId.sizeof;
	if (count > data.length / minRecordBytes) return false;
	header = SectionHeader(id, hooks, elementBytes, count);
	return true;
}

private bool readSubgraphRecord(ref ecrs.context.Context self, ref const(ubyte)[] data, ref const SectionHeader header, size_t localCount, const(EntityId)[] localToTarget, SpliceConflict onConflict, ref fp.dynarray.DynamicArray!ubyte scratchBuf) @trusted {
	EntityId localOwner;
	if (!take(data, &localOwner, localOwner.sizeof) || localOwner == invalidEntity || localOwner > localCount) return false;
	immutable targetOwner = localToTarget[localOwner];
	if (self.hasComponent(targetOwner, header.id)) {
		final switch (onConflict) {
			case SpliceConflict.reject: return false;
			case SpliceConflict.keepExisting:
				return skipSubgraphRecord(data, header.elementBytes, header.hooks, localToTarget.length, scratchBuf);
			case SpliceConflict.replace:
				if (!self.removeComponent(targetOwner, header.id)) return false;
				break;
		}
	}
	immutable decode = header.hooks.deserializeFunction;
	if (decode is null && data.length < header.elementBytes) return false;
	void* component = self.addComponent(targetOwner, header.id, header.elementBytes);
	if (component is null) return false;
	if (decode !is null ? !decode(component, data) : !take(data, component, header.elementBytes)) return false;
	if (header.hooks.visitFunction !is null) {
		auto checker = RangeChecker(localToTarget.length, true);
		header.hooks.visitFunction(component, &checkEntityRange, &checker);
		if (!checker.valid) return false;
	}
	if (header.hooks.remapFunction !is null) header.hooks.remapFunction(component, localToTarget);
	return true;
}

private bool readSubgraphSection(ref ecrs.context.Context self, ref const(ubyte)[] data, size_t localCount, const(EntityId)[] localToTarget, SpliceConflict onConflict, ref fp.dynarray.DynamicArray!ubyte scratchBuf) @trusted {
	SectionHeader header;
	if (!readSubgraphSectionHeader(data, header)) return false;
	foreach (_; 0 .. header.count)
		if (!readSubgraphRecord(self, data, header, localCount, localToTarget, onConflict, scratchBuf)) return false;
	return true;
}

private bool spliceSubgraph(ref ecrs.context.Context self, ref SplicedSubgraph out_, const(ubyte)[] data, const(EntityId)[] externalBindings, const(EntityId)[] preboundSlots, SpliceConflict onConflict) @trusted {
	char[4] fileMagic;
	uint fileVersion;
	ulong localCount, externalCount, sections;
	if (!take(data, fileMagic.ptr, subgraphMagic.length) || fileMagic != subgraphMagic) return false;
	if (!take(data, &fileVersion, fileVersion.sizeof) || fileVersion != formatVersion) return false;
	if (!take(data, &localCount, localCount.sizeof) || localCount > maxEntities) return false;
	if (!take(data, &externalCount, externalCount.sizeof) || externalCount > maxEntities) return false;
	if (!take(data, &sections, sections.sizeof) || sections > data.length / (3 * ulong.sizeof + 1)) return false;
	if (!validateSpliceTargets(self, cast(size_t) localCount, cast(size_t) externalCount, externalBindings, preboundSlots)) return false;

	immutable mapLength = 1 + cast(size_t) localCount + cast(size_t) externalCount;
	auto mapPtr = cast(EntityId*) fp.pointer.allocator(null, mapLength * EntityId.sizeof);
	if (mapPtr is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(mapPtr, 0);
	auto localToTarget = mapPtr[0 .. mapLength];
	localToTarget[invalidEntity] = invalidEntity;

	if (localCount > 0 && fp.dynarray.growToSize(out_.entities, cast(size_t) localCount) is null) return false;

	self.beginTransaction();
	bool committed = false;
	scope(exit) if (!committed) self.rollbackTransaction();

	foreach (i; 0 .. cast(size_t) localCount) {
		EntityId target = invalidEntity;
		if (i < preboundSlots.length && preboundSlots[i] != invalidEntity) target = preboundSlots[i];
		else {
			target = self.addEntity();
			if (target == invalidEntity) return false;
		}
		localToTarget[1 + i] = target;
		out_.entities[i] = target;
	}
	foreach (j; 0 .. cast(size_t) externalCount)
		localToTarget[1 + cast(size_t) localCount + j] = externalBindings[j];

	fp.dynarray.DynamicArray!ubyte scratchBuf;
	scope(exit) fp.dynarray.free(scratchBuf);
	foreach (_; 0 .. sections)
		if (!readSubgraphSection(self, data, cast(size_t) localCount, localToTarget, onConflict, scratchBuf)) return false;
	if (data.length != 0) return false;

	self.commitTransaction();
	committed = true;
	return true;
}


@system unittest {
	// A round trip keeps ids, values, relations of either arity and the freelist, skips opaque components without encoding hooks, and leaves no holes.
	static import ecrs.relation;
	static struct Size { float width = 0, height = 0; }
	alias Next = ecrs.relation.Relation!1;
	alias Many = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
	alias ManyTerms = ecrs.relation.Relation!(ecrs.relation.dynamicArity, ecrs.relation.Holds.terms);
	static struct Handle { int* pointer; }
	assert(ecrs.registry.hooksOf(ecrs.registry.componentId!Many()).opaque, "a dynamic relation is opaque, so only its hooks can encode it");

	auto saved = ecrs.context.create();
	scope(exit) ecrs.context.free(saved);
	EntityId[5] entity;
	foreach (i, ref id; entity) {
		id = ecrs.context.addEntity(saved);
		*ecrs.context.addComponent!Size(saved, id) = Size(i, -cast(float) i);
	}
	ecrs.context.addComponent!Next(saved, entity[0]).related[0] = entity[4];
	assert(fp.dynarray.pushBack(ecrs.context.addComponent!Many(saved, entity[1]).related, entity[2]), "dynamic relation added with one entity");
	auto many = ecrs.context.addComponent!Many(saved, entity[4]);
	assert(fp.dynarray.pushBack(many.related, entity[0]), "first related entity appended");
	assert(fp.dynarray.pushBack(many.related, entity[2]), "second related entity appended");
	assert(ecrs.context.addComponent!Many(saved, entity[2]) !is null, "component was added"); // empty
	auto terms = ecrs.context.addComponent!ManyTerms(saved, entity[0]);
	assert(fp.dynarray.pushBack(terms.related, ecrs.relation.Term()), "variable term appended");
	assert(fp.dynarray.pushBack(terms.related, ecrs.relation.Term(entity[4])), "entity term appended");
	assert(ecrs.context.addComponent!Handle(saved, entity[0]) !is null, "component was added");
	assert(ecrs.context.removeComponent!Size(saved, entity[2]), "component was removed"); // leaves a hole
	assert(ecrs.context.removeEntity(saved, entity[3]), "entity was removed");
	assert(ecrs.context.removeEntity(saved, entity[1]), "entity was removed");

	const encoded = serialize(saved);
	assert(!encoded.isNull, "serialize encoded the store");
	auto bytes = encoded.get;
	scope(exit) fp.dynarray.free(bytes);

	auto loaded = ecrs.context.create();
	scope(exit) ecrs.context.free(loaded);
	assert(deserialize(loaded, fp.dynarray.slice(bytes)), "deserialize accepts what serialize wrote");
	assert(ecrs.context.entityCount(loaded) == ecrs.context.entityCount(saved), "the loaded store has as many live entities as the saved one");
	assert(ecrs.context.getComponent!Size(loaded, entity[0]) == Size(0, 0), "a component keeps its value");
	assert(ecrs.context.getComponent!Size(loaded, entity[4]) == Size(4, -4), "a later entity's component keeps its value");
	assert(!ecrs.context.hasComponent!Size(loaded, entity[2]), "entity does not have component");
	assert(ecrs.context.getComponent!Next(loaded, entity[0]).related[0] == entity[4], "a fixed relation keeps its target");
	auto loadedMany = ecrs.context.getComponent!Many(loaded, entity[4]).related;
	assert(fp.dynarray.size(loadedMany) == 2, "a dynamic relation keeps its length");
	assert(loadedMany[0] == entity[0], "a dynamic relation keeps its first entity");
	assert(loadedMany[1] == entity[2], "a dynamic relation keeps its second entity");
	assert(loadedMany.ptr !is many.related.ptr, "a loaded dynamic relation owns its own list");
	assert(ecrs.context.getComponent!Many(loaded, entity[2]).related.isNull, "an empty dynamic relation loads empty");
	assert(!ecrs.context.hasComponent!Many(loaded, entity[1]), "entity does not have component"); // its entity was freed
	auto loadedTerms = ecrs.context.getComponent!ManyTerms(loaded, entity[0]).related;
	assert(fp.dynarray.size(loadedTerms) == 2, "a term relation keeps its length");
	assert(loadedTerms[0].isVariable, "a variable term stays a variable");
	assert(loadedTerms[1].constant == entity[4], "an entity term keeps its entity");
	assert(!ecrs.context.hasComponent!Handle(loaded, entity[0]), "entity does not have component");
	assert(ecrs.storage.slotCount(*ecrs.context.getStorage!Size(loaded)) == 2, "the loaded storage has no holes");
	assert(ecrs.context.addEntity(loaded) == ecrs.context.addEntity(saved), "the loaded freelist hands out the same id first");
	assert(ecrs.context.addEntity(loaded) == ecrs.context.addEntity(saved), "the loaded freelist hands out the same id second");

	// An empty context round-trips too.
	auto empty = ecrs.context.create();
	scope(exit) ecrs.context.free(empty);
	auto emptyBytes = serialize(empty).get;
	scope(exit) fp.dynarray.free(emptyBytes);
	auto reloaded = ecrs.context.create();
	scope(exit) ecrs.context.free(reloaded);
	assert(deserialize(reloaded, fp.dynarray.slice(emptyBytes)), "an empty store round-trips");
	assert(ecrs.context.entityCount(reloaded) == 1, "an empty store loads with only the invalid entity");
}

@system unittest {
	// Malformed data, an unknown name and failed allocations each fail, leaving a fresh context; truncation also cuts a dynamic relation short.
	static import ecrs.relation;
	static import fp.testing;
	alias Many = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
	static struct Stamp { long value; }
	auto saved = ecrs.context.create();
	scope(exit) ecrs.context.free(saved);
	foreach (i; 0 .. 3)
		ecrs.context.addComponent!Stamp(saved, ecrs.context.addEntity(saved)).value = i;
	foreach (EntityId related; 1 .. 4)
		assert(fp.dynarray.pushBack(ecrs.context.ensureComponent!Many(saved, 1).related, related), "appended related entity to relation component");
	assert(ecrs.context.removeEntity(saved, 2), "entity was removed");
	const encoded = serialize(saved);
	assert(!encoded.isNull, "serialize encoded the store");
	auto bytes = encoded.get;
	scope(exit) fp.dynarray.free(bytes);
	auto data = fp.dynarray.slice(bytes);

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	foreach (length; 0 .. data.length) {
		assert(!deserialize(context, data[0 .. length]), "truncated data is refused");
		assert(ecrs.context.entityCount(context) == 1, "a refused load leaves only the invalid entity");
	}

	auto corruptBytes = fp.dynarray.clone(bytes);
	assert(!corruptBytes.isNull, "copy of the encoding allocated");
	scope(exit) fp.dynarray.free(corruptBytes);
	auto corrupt = fp.dynarray.slice(corruptBytes);
	corrupt[0] = 'X';
	assert(!deserialize(context, corrupt), "data with a bad magic is refused");

	// Byte-swapping the native-endian version simulates a binary from the opposite endianness.
	fp.lifecycle.copy(corrupt, data);
	ubyte[4] swappedVersion = [data[7], data[6], data[5], data[4]];
	fp.lifecycle.copy(corrupt[4 .. 8], swappedVersion[]);
	assert(!deserialize(context, corrupt), "data from the opposite endianness is refused");

	enum name = ecrs.registry.componentName!Stamp;
	bool renamed = false;
	foreach (i; 0 .. data.length - name.length)
		if (cast(const(char)[]) data[i .. i + name.length] == name) {
			fp.lifecycle.copy(corrupt, data);
			corrupt[i + name.length - 1] = '?';
			assert(!deserialize(context, corrupt), "an unknown component name is refused");
			renamed = true;
		}
	assert(renamed, "the encoding names the component");

	foreach (allowed; 0 .. 64) {
		auto previous = fp.testing.limitAllocations(allowed);
		immutable loaded = deserialize(context, data);
		fp.testing.restoreAllocator(previous);
		if (!loaded) {
			assert(ecrs.context.entityCount(context) <= 1, "a refused load leaves at most the invalid entity");
			continue;
		}
		assert(ecrs.context.getComponent!Stamp(context, 3).value == 2, "the loaded component keeps its value");
		assert(fp.dynarray.size(ecrs.context.getComponent!Many(context, 1).related) == 3, "the loaded dynamic relation keeps its length");
		break;
	}
	assert(ecrs.context.entityCount(context) == 3, "the loaded store has the saved live entities");

	auto previous = fp.testing.limitAllocations(0);
	assert(serialize(saved).isNull, "serialize returns empty on allocation refusal");
	fp.testing.restoreAllocator(previous);
}

@system unittest {
	// Subgraph splice remaps fixed, dynamic, and RelatesEach components into a non-empty store and rolls back on failure.
	static import ecrs.relation;
	static import fp.testing;
	static struct Label { uint value; }
	static struct Transient { uint cache; }
	alias Next = ecrs.relation.Relation!1;
	alias Children = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
	static struct Item { mixin ecrs.relation.Relates!"target"; uint tag; }
	static struct ItemList { mixin ecrs.relation.RelatesEach!Item; }

	auto source = ecrs.context.create();
	scope(exit) ecrs.context.free(source);
	immutable extA = ecrs.context.addEntity(source);
	immutable extB = ecrs.context.addEntity(source);
	immutable stub = ecrs.context.addEntity(source);
	immutable helper = ecrs.context.addEntity(source);
	immutable bodyNode = ecrs.context.addEntity(source);
	ecrs.context.addComponent!Label(source, stub).value = 10;
	ecrs.context.addComponent!Transient(source, stub).cache = 99;
	ecrs.context.addComponent!Next(source, stub).related[0] = extA;
	ecrs.context.addComponent!Label(source, helper).value = 20;
	ecrs.context.addComponent!Next(source, helper).related[0] = extB;
	ecrs.context.addComponent!Label(source, bodyNode).value = 30;
	assert(fp.dynarray.pushBack(ecrs.context.ensureComponent!Children(source, stub).related, bodyNode), "body linked under stub");
	assert(fp.dynarray.pushBack(ecrs.context.ensureComponent!Children(source, bodyNode).related, helper), "helper linked under body");
	assert(fp.dynarray.pushBack(ecrs.context.ensureComponent!ItemList(source, bodyNode).items, Item([extA], 7)), "item references external");
	assert(fp.dynarray.pushBack(ecrs.context.ensureComponent!ItemList(source, bodyNode).items, Item([stub], 8)), "item references prebound stub");

	// Tier 1: serialize only `stub`, excluding `Transient` and `Children`.
	immutable EntityId[1] tier1Entities = [stub];
	immutable ecrs.registry.ComponentId[2] tier1Exclude = [ecrs.registry.componentId!Transient(), ecrs.registry.componentId!Children()];
	auto tier1 = serializeSubgraph(source, tier1Entities[], tier1Exclude[]).get;
	scope(exit) free(tier1);
	assert(fp.dynarray.size(tier1.externals) == 1, "tier1 recorded one external");
	assert(tier1.externals[0] == extA, "tier1 external matches extA");

	// Tier 2: serialize `stub` (for its `Children`), `bodyNode`, and `helper`, excluding `Transient`.
	immutable EntityId[3] tier2Entities = [stub, bodyNode, helper];
	immutable ecrs.registry.ComponentId[1] tier2Exclude = [ecrs.registry.componentId!Transient()];
	auto tier2 = serializeSubgraph(source, tier2Entities[], tier2Exclude[]).get;
	scope(exit) free(tier2);
	assert(fp.dynarray.size(tier2.externals) == 2, "tier2 recorded both externals");

	// Splice into a non-empty host context with existing entities and a freed slot.
	auto host = ecrs.context.create();
	scope(exit) ecrs.context.free(host);
	immutable hostExisting = ecrs.context.addEntity(host);
	ecrs.context.addComponent!Label(host, hostExisting).value = 777;
	immutable hostFreed = ecrs.context.addEntity(host);
	immutable hostExtA = ecrs.context.addEntity(host);
	immutable hostExtB = ecrs.context.addEntity(host);
	assert(ecrs.context.removeEntity(host, hostFreed), "freed middle entity");

	immutable EntityId[1] tier1Bindings = [hostExtA];
	auto spliced1 = deserializeInto(host, fp.dynarray.slice(tier1.bytes), tier1Bindings[]).get;
	scope(exit) free(spliced1);
	immutable hostStub = spliced1.entities[0];
	assert(ecrs.context.getComponent!Label(host, hostStub).value == 10, "tier1 label spliced");
	assert(ecrs.context.getComponent!Next(host, hostStub).related[0] == hostExtA, "tier1 external bound");
	assert(!ecrs.context.hasComponent!Transient(host, hostStub), "excluded component omitted");
	assert(!ecrs.context.hasComponent!Children(host, hostStub), "tier2 children not loaded yet");

	// Map tier2 externals in order returned by serializeSubgraph.
	EntityId[2] tier2Bindings;
	foreach (index, ext; fp.dynarray.slice(tier2.externals))
		tier2Bindings[index] = ext == extA ? hostExtA : hostExtB;
	immutable EntityId[1] prebound = [hostStub];

	// Reject policy fails cleanly when prebound `hostStub` already has `Label`.
	immutable countBeforeReject = ecrs.context.entityCount(host);
	assert(deserializeInto(host, fp.dynarray.slice(tier2.bytes), tier2Bindings[], prebound[], SpliceConflict.reject).isNull, "reject refuses prebound conflict");
	assert(ecrs.context.entityCount(host) == countBeforeReject, "reject rolled back allocated entities");
	assert(!ecrs.context.hasComponent!Children(host, hostStub), "reject rolled back added components");

	// KeepExisting preserves an edited component on `hostStub` while attaching Tier 2 children and fresh body/helper entities.
	ecrs.context.getForWriting!Label(host, hostStub).value = 111;
	auto spliced2 = deserializeInto(host, fp.dynarray.slice(tier2.bytes), tier2Bindings[], prebound[], SpliceConflict.keepExisting).get;
	scope(exit) free(spliced2);
	assert(spliced2.entities[0] == hostStub, "prebound stub kept its entity id");
	immutable hostBody = spliced2.entities[1], hostHelper = spliced2.entities[2];
	assert(ecrs.context.getComponent!Label(host, hostStub).value == 111, "keepExisting kept host label");
	assert(ecrs.context.getComponent!Label(host, hostBody).value == 30, "body label spliced");
	assert(ecrs.context.getComponent!Label(host, hostHelper).value == 20, "helper label spliced");
	assert(ecrs.context.getComponent!Children(host, hostStub).related[0] == hostBody, "stub children points to remapped body");
	assert(ecrs.context.getComponent!Children(host, hostBody).related[0] == hostHelper, "body children points to remapped helper");
	assert(ecrs.context.getComponent!Next(host, hostHelper).related[0] == hostExtB, "helper points to remapped extB");
	auto hostItems = ecrs.context.getComponent!ItemList(host, hostBody).items;
	assert(fp.dynarray.size(hostItems) == 2, "RelatesEach items preserved");
	assert(hostItems[0].target == hostExtA, "RelatesEach external remapped");
	assert(hostItems[0].tag == 7, "RelatesEach external tag preserved");
	assert(hostItems[1].target == hostStub, "RelatesEach prebound ref remapped");
	assert(hostItems[1].tag == 8, "RelatesEach prebound tag preserved");
	assert(ecrs.context.getComponent!Label(host, hostExisting).value == 777, "unrelated host entity untouched");

	// Allocation refusal during splice rolls back without touching host entities or components.
	auto tier2Slice = fp.dynarray.slice(tier2.bytes);
	immutable countBeforeOom = ecrs.context.entityCount(host);
	foreach (allowed; 0 .. 24) {
		auto previous = fp.testing.limitAllocations(allowed);
		std.typecons.Nullable!SplicedSubgraph attempt;
		attempt = deserializeInto(host, tier2Slice, tier2Bindings[], prebound[], SpliceConflict.replace);
		fp.testing.restoreAllocator(previous);
		if (attempt.isNull) {
			assert(ecrs.context.entityCount(host) == countBeforeOom, "OOM splice rolled back entity count");
			assert(ecrs.context.getComponent!Label(host, hostStub).value == 111, "OOM splice restored prebound component");
			continue;
		}
		auto ok = attempt.get;
		free(ok);
		assert(ecrs.context.getComponent!Label(host, hostStub).value == 10, "replace overwrote prebound label");
		break;
	}

	// Truncation, bad external count, freed prebound target, and duplicate prebound targets are rejected cleanly.
	foreach (size; 0 .. tier1.bytes.size)
		assert(deserializeInto(host, fp.dynarray.slice(tier1.bytes)[0 .. size], tier1Bindings[]).isNull, "truncated subgraph rejected");
	assert(deserializeInto(host, fp.dynarray.slice(tier1.bytes), null).isNull, "mismatched external count rejected");
	immutable EntityId[1] freedPrebound = [hostFreed];
	assert(deserializeInto(host, fp.dynarray.slice(tier1.bytes), tier1Bindings[], freedPrebound[]).isNull, "freed prebound slot rejected");
	immutable EntityId[2] dupPrebound = [hostStub, hostStub];
	assert(deserializeInto(host, tier2Slice, tier2Bindings[], dupPrebound[]).isNull, "duplicate prebound slot rejected");
}
