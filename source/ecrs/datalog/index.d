/// Tuple scanning, sorting, deduplicated insertion, and lazy column indexes for `ecrs.datalog`.
module ecrs.datalog.index;

static import bc.monitor;
static import ecrs.context;
import ecrs.context : addComponent, ensureComponent, findComponent, generation, getStorage, hasComponent;
static import ecrs.datalog.program;
static import ecrs.registry;
static import ecrs.storage;
import ecrs.storage : slotOwnersOf;
static import fp.algorithms;
static import fp.dynarray;
import fp.dynarray : back, clear, concatenate, grow, pushBack, removeLast, size, slice;
static import fp.lifecycle;
static import fp.pointer;
static import std.algorithm.sorting;
static import std.typecons;

@nogc nothrow:


// --- package types and tuple operations --------------------------------------

/// Callback receiving one relation tuple `(owner, columns...)`.
package(ecrs.datalog) alias TupleVisitor = void delegate(const(ecrs.registry.EntityId)[]) @nogc nothrow;

/// Whether an owner's list of tuples is kept sorted, as a derived relation's is, so lookups may binary-search it.
package(ecrs.datalog) enum ListOrder { unsorted, sorted }

/// A borrowed slice of a cached column index, valid for the duration of a join.
package(ecrs.datalog) struct CachedIndex {
	const(ecrs.datalog.program.IndexEntry)[] entries; /// The index's entries.
	ecrs.registry.CompactComponentId relation; /// The indexed relation.
	uint column; /// The indexed column.
}

/// Calls `visit` with each tuple `entity` owns in `relation`, owner first.
package(ecrs.datalog) void forEachTuple(const ref ecrs.context.Context context, ecrs.registry.ComponentId relation, ecrs.registry.RelationShape shape, ecrs.registry.EntityId entity, scope TupleVisitor visit) @trusted {
	auto component = context.findComponent(entity, relation);
	if (component is null) return;
	forEachValueTuple(component, shape, entity, visit);
}

/// Ditto, reading `slot` directly from `storage` when the caller already has both.
package(ecrs.datalog) void forEachSlotTuple(const ref ecrs.storage.Storage storage, ecrs.registry.RelationShape shape, size_t slot, ecrs.registry.EntityId entity, scope TupleVisitor visit) @trusted {
	forEachValueTuple(ecrs.storage.get(storage, slot), shape, entity, visit);
}

/// Ditto, but only tuples whose first column is `first`, found by binary search in a derived relation's sorted list.
package(ecrs.datalog) void forEachTupleStarting(const ref ecrs.context.Context context, ecrs.registry.ComponentId relation, ecrs.registry.RelationShape shape, ecrs.registry.EntityId entity, ecrs.registry.EntityId first, scope TupleVisitor visit) @trusted {
	if (!shape.dynamic) return forEachTuple(context, relation, shape, entity, visit);
	auto component = context.findComponent(entity, relation);
	if (component is null) return;
	auto list = (*cast(const(fp.dynarray.DynamicArray!(ecrs.registry.EntityId))*) component).slice;
	immutable columns = shape.columns;
	assert(columns > 0, "dynamic relation has no columns");
	assert(columns < ecrs.datalog.program.maxArity, "dynamic relation past maxArity");
	immutable groups = list.length / columns;
	size_t lowest = 0, highest = groups;
	while (lowest < highest) {
		immutable middle = (lowest + highest) / 2;
		if (list[middle * columns] < first) lowest = middle + 1;
		else highest = middle;
	}
	assert(lowest == groups || list[lowest * columns] >= first, "binary search stopped before key");
	ecrs.registry.EntityId[ecrs.datalog.program.maxArity] tuple;
	tuple[0] = entity;
	for (; lowest < groups && list[lowest * columns] == first; ++lowest) {
		fp.lifecycle.copy(tuple[1 .. 1 + columns], list[lowest * columns .. lowest * columns + columns]);
		visit(tuple[0 .. 1 + columns]);
	}
}

/// Whether `tuple` holds in `relation` inside `context`; with `ListOrder.sorted`, binary-searches the owner's derived list.
package(ecrs.datalog) bool holds(const ref ecrs.context.Context context, ecrs.registry.ComponentId relation, ecrs.registry.RelationShape shape, const(ecrs.registry.EntityId)[] tuple, ListOrder order = ListOrder.unsorted) @trusted {
	assert(tuple.length == 1 + shape.columns, "tuple of wrong arity for relation");

	auto component = context.findComponent(tuple[0], relation);
	if (component is null) return false;
	if (!shape.dynamic) return (cast(const(ecrs.registry.EntityId)*) component)[0 .. shape.columns] == tuple[1 .. $];
	auto list = (*cast(const(fp.dynarray.DynamicArray!(ecrs.registry.EntityId))*) component).slice;
	immutable columns = shape.columns;
	if (order == ListOrder.sorted) {
		size_t lowest = 0, highest = list.length / columns;
		while (lowest < highest) {
			immutable middle = (lowest + highest) / 2;
			if (lessTuple(list[middle * columns .. middle * columns + columns], tuple[1 .. $])) lowest = middle + 1;
			else highest = middle;
		}
		return lowest < list.length / columns && list[lowest * columns .. lowest * columns + columns] == tuple[1 .. $];
	}
	for (size_t i = 0; i + columns <= list.length; i += columns)
		if (list[i .. i + columns] == tuple[1 .. $]) return true;
	return false;
}

/// Lexicographical comparison of two equal-arity tuples.
package(ecrs.datalog) bool lessTuple(const(ecrs.registry.EntityId)[] left, const(ecrs.registry.EntityId)[] right) {
	assert(left.length == right.length, "comparing tuples of different arities");

	foreach (i; 0 .. left.length)
		if (left[i] != right[i]) return left[i] < right[i];
	return false;
}

/// Sorts flat `arity`-wide rows, dropping repeats; up to two ids pack as wide as the largest needs.
/// False on allocation failure, leaving `rows` unsorted.
package(ecrs.datalog) bool sortUnique(ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) rows, size_t arity) @trusted {
	assert(arity > 0, "arity must be positive");
	assert(rows.size % arity == 0, "rows are not whole tuples");

	immutable rowCount = rows.size / arity;
	if (rowCount <= 1) return true;
	size_t kept = 0;
	if (arity <= 2) {
		ecrs.registry.EntityId all = 0;
		foreach (id; rows.slice) all |= id;
		size_t width = 0;
		while (width < ecrs.registry.EntityId.sizeof * 8 && (all >> width) != 0) ++width;
		immutable radix = rowCount >= radixThreshold;
		auto storage = cast(ulong*) fp.pointer.allocator(null, (radix ? 2 * rowCount : rowCount) * ulong.sizeof);
		if (storage is null) return false;
		scope(exit) cast(void) fp.pointer.allocator(storage, 0);
		foreach (i; 0 .. rowCount)
			storage[i] = arity == 1 ? rows[i] : (cast(ulong) rows[2 * i] << width) | rows[2 * i + 1];
		auto keys = storage[0 .. rowCount];
		if (radix) keys = fp.algorithms.radixSort(keys, storage[rowCount .. 2 * rowCount], arity * width);
		else std.algorithm.sorting.sort(keys);
		immutable ulong low = (1UL << width) - 1;
		foreach (i; 0 .. rowCount) {
			if (i > 0 && keys[i] == keys[i - 1]) continue;
			if (arity == 1) rows[kept] = cast(ecrs.registry.EntityId) keys[i];
			else {
				rows[2 * kept] = cast(ecrs.registry.EntityId)(keys[i] >> width);
				rows[2 * kept + 1] = cast(ecrs.registry.EntityId)(keys[i] & low);
			}
			++kept;
		}
		cast(void) rows.removeLast((rowCount - kept) * arity);
		foreach (i; 1 .. kept) assert(lessTuple(rows[(i - 1) * arity .. i * arity], rows[i * arity .. (i + 1) * arity]), "packed rows out of order or repeated");
		return true;
	}

	auto order = cast(size_t*) fp.pointer.allocator(null, rowCount * size_t.sizeof);
	if (order is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(order, 0);
	foreach (i; 0 .. rowCount) order[i] = i;
	std.algorithm.sorting.sort!((left, right) => lessTuple(rows[left * arity .. left * arity + arity], rows[right * arity .. right * arity + arity]))(order[0 .. rowCount]);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) sorted;
	foreach (i; 0 .. rowCount) {
		auto row = rows[order[i] * arity .. order[i] * arity + arity];
		if (kept > 0 && sorted[(kept - 1) * arity .. kept * arity] == row) continue;
		if (!sorted.concatenate(row)) {
			fp.dynarray.free(sorted);
			return false;
		}
		++kept;
	}
	fp.dynarray.free(rows);
	rows = sorted;

	assert(rows.size == kept * arity, "sorted rows wrong size");
	assert(kept <= rowCount, "sorted rows grew");
	return true;
}

/// Merges sorted, unique `rows` into a derived relation from the back, appending the new ones to `delta`.
/// False if allocation fails.
package(ecrs.datalog) bool insertFacts(ref ecrs.context.Context context, ecrs.registry.ComponentId relation, const(ecrs.registry.EntityId)[] rows, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) delta) @trusted {
	immutable shape = ecrs.registry.hooksOf(relation).shape;
	immutable columns = shape.columns, arity = 1 + columns;
	immutable rowCount = rows.length / arity;
	assert(rows.length % arity == 0, "facts are not whole tuples");
	assert(columns == 0 || shape.dynamic, "deriving into non-list relation");
	const(ecrs.context.Context)* view = &context;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fresh; // this owner's new rows, without the owner
	scope(exit) fp.dynarray.free(fresh);

	for (size_t start = 0, end; start < rowCount; start = end) {
		immutable entity = rows[start * arity];
		for (end = start + 1; end < rowCount && rows[end * arity] == entity; ++end) {}
		if (columns == 0) {
			if (context.hasComponent(entity, relation)) continue;
			if (context.addComponent(entity, relation) is null || !delta.pushBack(entity)) return false;
			continue;
		}

		// Searched through a const view, so an owner gaining nothing leaves the relation's generation alone, and a round deriving nothing new changes nothing.
		auto found = (*view).findComponent(entity, relation);
		const(ecrs.registry.EntityId)[] old = found is null ? null : (*cast(const(fp.dynarray.DynamicArray!(ecrs.registry.EntityId))*) found).slice;
		if (columns == 1) {
			if (!insertBinaryOwner(context, relation, entity, old, rows[start * 2 .. end * 2], fresh, delta)) return false;
		} else {
			if (!insertTupleOwner(context, relation, columns, entity, old, rows[start * arity .. end * arity], fresh, delta)) return false;
		}
	}

	assert(delta.size % arity == 0, "delta is not whole tuples");
	return true;
}

/// `relation`'s index on `column`, rebuilt if stale, or null on refused allocation; the store is fixed during a join, so parallel joins share it.
package(ecrs.datalog) std.typecons.Nullable!CachedIndex indexOn(ref ecrs.datalog.program.Program self, const ref ecrs.context.Context context, ecrs.registry.ComponentId relation, size_t column) @trusted {
	assert(column >= 1, "index on owner column");
	assert(column < ecrs.datalog.program.maxArity, "index past maxArity");

	immutable currentGeneration = context.generation(relation);
	inout(ecrs.datalog.program.Index)* find(inout(fp.dynarray.DynamicArray!(ecrs.datalog.program.Index)) indexes) {
		foreach (ref candidate; indexes.slice)
			if (candidate.relation == relation && candidate.column == column) return &candidate;
		return null;
	}

	{
		auto indexes = bc.monitor.read(self.indexes);
		if (auto current = find(indexes.value))
			if (current.generation == currentGeneration) return typeof(return)(CachedIndex(current.entries.slice, cast(ecrs.registry.CompactComponentId) relation, cast(uint) column));
	}

	auto indexes = bc.monitor.write(self.indexes);
	ecrs.datalog.program.Index* index = find(indexes.value);
	if (index is null) {
		if (!indexes.value.pushBack(ecrs.datalog.program.Index(relation, column, size_t.max))) return typeof(return).init;
		index = indexes.value.back;
	}

	if (index.generation != currentGeneration) {
		index.generation = size_t.max;
		index.entries.clear();
		bool built = true;
		if (auto storage = context.getStorage(relation)) {
			immutable shape = ecrs.registry.hooksOf(relation).shape;
			foreach (slot, slotOwner; (*storage).slotOwnersOf) {
				if (slotOwner == ecrs.registry.invalidEntity) continue;
				forEachSlotTuple(*storage, shape, slot, slotOwner, (tuple) {
					if (tuple[column] != ecrs.registry.invalidEntity) built = built && index.entries.pushBack(ecrs.datalog.program.IndexEntry(tuple[column], slotOwner));
				});
			}
		}
		if (!built) return typeof(return).init;
		settle(index.entries);
		index.generation = currentGeneration;
	}

	assert(index.relation == relation, "index for wrong relation");
	assert(index.column == column, "index for wrong column");
	assert(index.generation == currentGeneration, "index is stale");
	return typeof(return)(CachedIndex(index.entries.slice, cast(ecrs.registry.CompactComponentId) relation, cast(uint) column));
}

/// Folds facts just inserted into `relation` into the indexes current at generation `before`, so a round pays for its delta, not a rebuild.
package(ecrs.datalog) void extendIndexes(ref ecrs.datalog.program.Program self, const ref ecrs.context.Context context, ecrs.registry.ComponentId relation, size_t before, const fp.dynarray.DynamicArray!(ecrs.registry.EntityId) delta, size_t arity) @trusted {
	immutable after = context.generation(relation);
	assert(after >= before, "generation went backwards");
	assert(delta.size % arity == 0, "delta is not whole tuples");
	immutable rowCount = delta.size / arity;
	fp.dynarray.DynamicArray!(ecrs.datalog.program.IndexEntry) fresh;
	scope(exit) fp.dynarray.free(fresh);
	auto indexes = bc.monitor.write(self.indexes);
	foreach (ref index; indexes.value.slice) {
		if (index.relation != relation || index.generation != before) continue;
		fresh.clear();
		bool extended = true;
		foreach (i; 0 .. rowCount) {
			auto row = delta[i * arity .. i * arity + arity];
			if (row[index.column] != ecrs.registry.invalidEntity)
				extended = extended && fresh.pushBack(ecrs.datalog.program.IndexEntry(row[index.column], row[0]));
		}
		if (extended) extended = mergeEntries(index.entries, fresh);
		// An index that could not grow is merely stale: `indexOn` rebuilds it.
		index.generation = extended ? after : size_t.max;
	}
}

/// Binary searches `entries` for all index entries matching `key`.
package(ecrs.datalog) const(ecrs.datalog.program.IndexEntry)[] lookup(const(ecrs.datalog.program.IndexEntry)[] entries, ecrs.registry.EntityId key) {
	size_t lowest = 0, highest = entries.length;
	while (lowest < highest) {
		immutable middle = (lowest + highest) / 2;
		if (entries[middle].key < key) lowest = middle + 1;
		else highest = middle;
	}
	size_t end = lowest;
	while (end < entries.length && entries[end].key == key) ++end;

	assert(lowest == 0 || entries[lowest - 1].key < key, "lookup stopped past key");
	assert(end == entries.length || entries[end].key > key, "lookup missed entries for key");
	return entries[lowest .. end];
}


// --- helpers -----------------------------------------------------------------

private enum size_t radixThreshold = 256;

private void forEachValueTuple(const(void)* component, ecrs.registry.RelationShape shape, ecrs.registry.EntityId entity, scope TupleVisitor visit) @trusted {
	ecrs.registry.EntityId[ecrs.datalog.program.maxArity] tuple;
	tuple[0] = entity;
	immutable arity = 1 + shape.columns;
	assert(arity <= ecrs.datalog.program.maxArity, "relation wider than maxArity");
	if (!shape.dynamic) {
		fp.lifecycle.copy(tuple[1 .. arity], (cast(const(ecrs.registry.EntityId)*) component)[0 .. shape.columns]);
		visit(tuple[0 .. arity]);
		return;
	}
	auto list = (*cast(const(fp.dynarray.DynamicArray!(ecrs.registry.EntityId))*) component).slice;
	assert(shape.columns > 0, "dynamic relation with no columns would never advance");
	assert(list.length % shape.columns == 0, "relation list is not whole tuples");
	if (shape.columns == 1) {
		foreach (related; list) {
			tuple[1] = related;
			visit(tuple[0 .. 2]);
		}
		return;
	}
	for (size_t i = 0; i + shape.columns <= list.length; i += shape.columns) {
		fp.lifecycle.copy(tuple[1 .. arity], list[i .. i + shape.columns]);
		visit(tuple[0 .. arity]);
	}
}

private bool insertBinaryOwner(ref ecrs.context.Context context, ecrs.registry.ComponentId relation, ecrs.registry.EntityId entity, const(ecrs.registry.EntityId)[] old, const(ecrs.registry.EntityId)[] ownerRows, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fresh, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) delta) @trusted {
	immutable count = ownerRows.length / 2;
	immutable existing = old.length;
	fresh.clear();
	if (fp.dynarray.reserveAtLeast(fresh, count) is null || fp.dynarray.reserveAtLeast(delta, delta.size + ownerRows.length) is null)
		return false;
	if (existing == 0) {
		auto list = cast(fp.dynarray.DynamicArray!(ecrs.registry.EntityId)*) context.ensureComponent(entity, relation);
		if (list is null || (*list).grow(count) is null) return false;
		auto destination = (*list).slice;
		foreach (i; 0 .. count) destination[i] = ownerRows[i * 2 + 1];
		cast(void) delta.concatenate(ownerRows); // reserved above
		return true;
	}
	size_t lowest = 0;
	foreach (i; 0 .. count) {
		immutable related = ownerRows[i * 2 + 1];
		size_t highest = lowest, step = 1;
		while (highest < existing && old[highest] < related) {
			lowest = highest + 1;
			highest = lowest + step;
			step *= 2;
		}
		if (highest > existing) highest = existing;
		while (lowest < highest) {
			immutable middle = (lowest + highest) / 2;
			if (old[middle] < related) lowest = middle + 1;
			else highest = middle;
		}
		if (lowest < existing && old[lowest] == related) continue;
		cast(void) fresh.pushBack(related); // reserved above
		cast(void) delta.pushBack(entity); // reserved above
		cast(void) delta.pushBack(related); // reserved above
	}
	immutable added = fresh.size;
	if (added == 0) return true;
	auto list = cast(fp.dynarray.DynamicArray!(ecrs.registry.EntityId)*) context.ensureComponent(entity, relation);
	if (list is null || (*list).grow(added) is null) return false;
	auto all = (*list).slice;
	size_t oldEnd = existing, freshEnd = added, writeEnd = existing + added;
	while (freshEnd > 0) {
		if (oldEnd > 0 && fresh[freshEnd - 1] < all[oldEnd - 1]) all[--writeEnd] = all[--oldEnd];
		else all[--writeEnd] = fresh[--freshEnd];
	}

	assert(writeEnd == oldEnd, "merge left gap or overran old rows");
	foreach (position; 1 .. existing + added) assert(all[position - 1] < all[position], "merged relation out of order or repeated");
	return true;
}

private bool insertTupleOwner(ref ecrs.context.Context context, ecrs.registry.ComponentId relation, size_t columns, ecrs.registry.EntityId entity, const(ecrs.registry.EntityId)[] old, const(ecrs.registry.EntityId)[] ownerRows, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fresh, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) delta) @trusted {
	immutable arity = 1 + columns;
	immutable count = ownerRows.length / arity;
	immutable existing = old.length / columns;
	fresh.clear();
	size_t lowest = 0;
	foreach (i; 0 .. count) {
		auto row = ownerRows[i * arity + 1 .. i * arity + arity];
		size_t highest = lowest, step = 1;
		while (highest < existing && lessTuple(old[highest * columns .. highest * columns + columns], row)) {
			lowest = highest + 1;
			highest = lowest + step;
			step *= 2;
		}
		if (highest > existing) highest = existing;
		while (lowest < highest) {
			immutable middle = (lowest + highest) / 2;
			if (lessTuple(old[middle * columns .. middle * columns + columns], row)) lowest = middle + 1;
			else highest = middle;
		}
		if (lowest < existing && old[lowest * columns .. lowest * columns + columns] == row) continue;
		assert(lowest == existing || lessTuple(row, old[lowest * columns .. lowest * columns + columns]), "merge position after row");
		if (!fresh.concatenate(row) || !delta.concatenate(ownerRows[i * arity .. i * arity + arity])) return false;
	}
	immutable added = fresh.size / columns;
	if (added == 0) return true;
	auto list = cast(fp.dynarray.DynamicArray!(ecrs.registry.EntityId)*) context.ensureComponent(entity, relation);
	if (list is null || (*list).grow(added * columns) is null) return false;
	auto all = (*list).slice;
	size_t oldEnd = existing, freshEnd = added, writeEnd = existing + added;
	while (freshEnd > 0) {
		if (oldEnd > 0 && lessTuple(fresh[(freshEnd - 1) * columns .. freshEnd * columns], all[(oldEnd - 1) * columns .. oldEnd * columns])) {
			--oldEnd;
			fp.lifecycle.copy(all[(writeEnd - 1) * columns .. writeEnd * columns], all[oldEnd * columns .. oldEnd * columns + columns]);
		} else {
			--freshEnd;
			fp.lifecycle.copy(all[(writeEnd - 1) * columns .. writeEnd * columns], fresh[freshEnd * columns .. freshEnd * columns + columns]);
		}
		--writeEnd;
	}

	assert(writeEnd == oldEnd, "merge left gap or overran old rows");
	foreach (position; 1 .. existing + added) assert(lessTuple(all[(position - 1) * columns .. position * columns], all[position * columns .. (position + 1) * columns]), "merged relation out of order or repeated");
	return true;
}

private bool entryLess(ecrs.datalog.program.IndexEntry left, ecrs.datalog.program.IndexEntry right) {
	return left.key < right.key || (left.key == right.key && left.owner < right.owner);
}

private void settle(ref fp.dynarray.DynamicArray!(ecrs.datalog.program.IndexEntry) entries) @trusted {
	immutable entryCount = entries.size;
	if (entryCount <= 1) return;
	if (entryCount >= radixThreshold) {
		if (auto storage = cast(ulong*) fp.pointer.allocator(null, 2 * entryCount * ulong.sizeof)) {
			scope(exit) cast(void) fp.pointer.allocator(storage, 0);
			ecrs.registry.EntityId all = 0;
			foreach (entry; entries.slice) all |= entry.key | entry.owner;
			size_t width = 0;
			while (width < ecrs.registry.EntityId.sizeof * 8 && (all >> width) != 0) ++width;
			foreach (i; 0 .. entryCount)
				storage[i] = (cast(ulong) entries[i].key << width) | entries[i].owner;
			auto keys = fp.algorithms.radixSort(storage[0 .. entryCount], storage[entryCount .. 2 * entryCount], 2 * width);
			immutable ulong low = (1UL << width) - 1;
			size_t kept = 0;
			foreach (i; 0 .. entryCount) {
				if (i > 0 && keys[i] == keys[i - 1]) continue;
				entries[kept++] = ecrs.datalog.program.IndexEntry(cast(ecrs.registry.EntityId)(keys[i] >> width), cast(ecrs.registry.EntityId)(keys[i] & low));
			}
			cast(void) entries.removeLast(entryCount - kept);
			foreach (i; 1 .. kept) assert(entryLess(entries[i - 1], entries[i]), "index entries out of order or repeated");
			return;
		}
	}
	std.algorithm.sorting.sort!entryLess(entries.slice);
	size_t kept = 1;
	foreach (i; 1 .. entryCount)
		if (entries[i] != entries[kept - 1]) entries[kept++] = entries[i];
	cast(void) entries.removeLast(entryCount - kept);

	foreach (i; 1 .. kept) assert(entryLess(entries[i - 1], entries[i]), "index entries out of order or repeated");
}

private bool mergeEntries(ref fp.dynarray.DynamicArray!(ecrs.datalog.program.IndexEntry) entries, ref fp.dynarray.DynamicArray!(ecrs.datalog.program.IndexEntry) fresh) @trusted {
	settle(fresh);
	if (fresh.size == 0) return true;
	immutable existing = entries.size;
	size_t kept = 0, lowest = 0;
	foreach (entry; fresh.slice) {
		size_t highest = lowest, step = 1;
		while (highest < existing && entryLess(entries[highest], entry)) {
			lowest = highest + 1;
			highest = lowest + step;
			step *= 2;
		}
		if (highest > existing) highest = existing;
		while (lowest < highest) {
			immutable middle = (lowest + highest) / 2;
			if (entryLess(entries[middle], entry)) lowest = middle + 1;
			else highest = middle;
		}
		if (lowest < existing && entries[lowest] == entry) continue;
		fresh[kept++] = entry;
	}
	if (kept == 0) return true;
	if (entries.grow(kept) is null) return false;
	auto all = entries.slice;
	size_t oldEnd = existing, freshEnd = kept, writeEnd = existing + kept;
	while (freshEnd > 0) {
		if (oldEnd > 0 && entryLess(fresh[freshEnd - 1], all[oldEnd - 1])) all[--writeEnd] = all[--oldEnd];
		else all[--writeEnd] = fresh[--freshEnd];
	}

	assert(writeEnd == oldEnd, "index merge left gap or overran old entries");
	foreach (position; 1 .. existing + kept) assert(entryLess(all[position - 1], all[position]), "merged index out of order or repeated");
	return true;
}


@system unittest {
	// `sortUnique` agrees with a comparison sort around `radixThreshold`: narrow ids, ids spanning several bytes, ids needing all 32 bits, and equal keys.
	static import fp.testing;
	enum maxRows = radixThreshold * 8;
	immutable ecrs.registry.EntityId[4] wide = [0, 1, 1u << 31, ecrs.registry.invalidEntity];
	foreach (arity; 1 .. 4)
		foreach (rowCount; [radixThreshold - 1, maxRows])
			foreach (kind; 0 .. 4) {
				fp.dynarray.DynamicArray!(ecrs.registry.EntityId) rows;
				scope(exit) fp.dynarray.free(rows);
				auto random = fp.algorithms.createRandom(3);
				foreach (i; 0 .. rowCount * arity) {
					immutable randomBits = cast(uint) fp.algorithms.nextRandom(random);
					immutable ecrs.registry.EntityId[4] pick = [7, randomBits % 600, randomBits % 70_000, wide[randomBits % 4]];
					assert(rows.pushBack(pick[kind]), "random id appended to the rows");
				}
				size_t[maxRows] order;
				foreach (i; 0 .. rowCount) order[i] = i;
				std.algorithm.sorting.sort!((left, right) => lessTuple(rows[left * arity .. left * arity + arity], rows[right * arity .. right * arity + arity]))(order[0 .. rowCount]);
				ecrs.registry.EntityId[maxRows * 3] expected;
				size_t unique = 0;
				foreach (i; 0 .. rowCount) {
					auto row = rows[order[i] * arity .. order[i] * arity + arity];
					if (unique > 0 && expected[(unique - 1) * arity .. unique * arity] == row) continue;
					fp.lifecycle.copy(expected[unique * arity .. unique * arity + arity], row);
					++unique;
				}

				assert(sortUnique(rows, arity), "rows sorted and deduplicated");
				assert(rows.slice == expected[0 .. unique * arity], "sortUnique matches a comparison sort with duplicates dropped");
			}

	// A refused allocation leaves the rows as they were, for any arity.
	foreach (arity; 1 .. 4) {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) rows;
		scope(exit) fp.dynarray.free(rows);
		foreach (i; 0 .. 6 * arity) assert(rows.pushBack(cast(ecrs.registry.EntityId) ((i * 7) % 5)), "row id appended");
		ecrs.registry.EntityId[18] before;
		fp.lifecycle.copy(before[0 .. 6 * arity], rows.slice);
		for (size_t allowed = 0;; ++allowed) {
			auto previous = fp.testing.limitAllocations(allowed);
			immutable sorted = sortUnique(rows, arity);
			fp.testing.restoreAllocator(previous);
			if (sorted) break;
			assert(rows.slice == before[0 .. 6 * arity], "a refused sortUnique leaves the rows unchanged");
		}
	}

	// Inserting only rows a derived relation already holds leaves its generation alone, which is what ends a stratum's rounds.
	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);
	immutable pairs = ecrs.datalog.program.derived(program, "test.datalog.insertPairs", 1);
	immutable tags = ecrs.datalog.program.derived(program, "test.datalog.insertTags", 0);
	immutable first = ecrs.context.addEntity(context), second = ecrs.context.addEntity(context);
	immutable ecrs.registry.EntityId[4] pairRows = [first, second, second, first];
	immutable ecrs.registry.EntityId[2] tagRows = [first, second];
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) delta;
	scope(exit) fp.dynarray.free(delta);
	foreach (i; 0 .. 2) {
		immutable relation = i == 0 ? pairs : tags;
		const(ecrs.registry.EntityId)[] rows = i == 0 ? pairRows[] : tagRows[];
		delta.clear();
		assert(insertFacts(context, relation, rows, delta), "new facts inserted");
		assert(delta.size == rows.length, "every new fact reaches the delta");
		immutable before = context.generation(relation);
		delta.clear();
		assert(insertFacts(context, relation, rows, delta), "repeated facts accepted");
		assert(delta.size == 0, "repeated facts add nothing to the delta");
		assert(context.generation(relation) == before, "storage generation stayed unchanged");
	}

	// Ternary (k > 1) derived merge with galloping, binary search, and backward merge, plus unsorted `holds`.
	immutable triples = ecrs.datalog.program.derived(program, "test.datalog.insertTriples", 2);
	immutable third = ecrs.context.addEntity(context), fourth = ecrs.context.addEntity(context);
	immutable ecrs.registry.EntityId[9] initialTriples = [first, second, first, first, second, third, first, third, fourth];
	immutable ecrs.registry.EntityId[12] moreTriples = [first, first, fourth, first, second, second, first, second, third, first, fourth, fourth];
	delta.clear();
	assert(insertFacts(context, triples, initialTriples[], delta), "initial ternary facts inserted");
	assert(delta.size == 9, "every initial ternary fact reaches the delta");
	delta.clear();
	assert(insertFacts(context, triples, moreTriples[], delta), "more ternary facts merged");
	assert(delta.size == 9, "only the new ternary facts reach the delta");
	immutable shape = ecrs.registry.hooksOf(triples).shape;
	immutable ecrs.registry.EntityId[3] present = [first, second, second];
	immutable ecrs.registry.EntityId[3] missing = [first, fourth, first];
	assert(holds(context, triples, shape, present[], ListOrder.sorted), "a present triple holds in a sorted list");
	assert(holds(context, triples, shape, present[], ListOrder.unsorted), "a present triple holds in an unsorted list");
	assert(!holds(context, triples, shape, missing[], ListOrder.sorted), "an absent triple does not hold in a sorted list");
	assert(!holds(context, triples, shape, missing[], ListOrder.unsorted), "an absent triple does not hold in an unsorted list");
}
