/// Binary serialization for a `Context`: `serialize` saves the entity table, freelist, and all serializable components into a byte buffer, and `deserialize` restores them into a fresh `Context`.
///
/// Entity ids (including freed ones) round-trip identically, so components that store entity ids—such as `ecrs.relation.Relation`—do not need remapping on load.
/// Plain-data components are copied as raw bytes; types with custom `serialize`/`deserialize` hooks (such as dynamic relations) use those hooks instead; opaque types containing pointers without custom hooks are skipped.
/// Components are matched by their registered name, so register all saved types (e.g. via `ecrs.registry.register`) before calling `deserialize`.
/// The format uses native endianness and struct layout; a binary from another endianness fails the native-endian version check.
module ecrs.serialization;

static import ecrs.context;
import ecrs.context : addComponent, addEntity, entityCount, getStorage, hasComponent, inTransaction, removeEntity, storageCount, validateInvariants;
static import ecrs.registry;
public import ecrs.registry : EntityId, invalidEntity;
static import ecrs.storage;
import ecrs.storage : empty, get, liveCount, owner, slotCount;
static import fp.dynarray;
import fp.dynarray : concatenate, reserveAtLeast, size, slice;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- public API --------------------------------------------------------------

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


// --- helpers -----------------------------------------------------------------

// Layout: magic, version, entity table size, freelist, then sections of (name, size, encoded, count, records).
private immutable char[4] magic = "ECRS";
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
