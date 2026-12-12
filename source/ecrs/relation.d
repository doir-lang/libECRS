/// Relation components linking entities together (`Relation!arity` and the `Relates` / `RelatesEach` mixins), plus `Term` for Datalog rules and queries.
module ecrs.relation;

static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
import fp.dynarray : concatenate, pushBack, size, slice, valid;
static import fp.lifecycle;
static import fp.pointer;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// A Datalog variable's number within one rule or query.
alias VariableId = uint;

/// A single argument in a Datalog atom or term-bearing relation: either a concrete entity id or an unbound variable (`variableId`).
///
/// Examples:
/// ---
/// Term variable;
/// Term entity = Term(ecrs.registry.EntityId(4));
/// assert(variable.isVariable);
/// assert(!entity.isVariable);
/// assert(entity.constant == 4);
/// ---
struct Term {
	union {
		ecrs.registry.EntityId constant; /// The entity, when `isVariable` is false.
		VariableId variableId; /// The variable, when `isVariable` is true.
	}
	bool isVariable = true; /// Whether this is a variable rather than an entity.

	/// A term naming entity `entity`.
	this(ecrs.registry.EntityId entity) @nogc nothrow {
		isVariable = false;
		constant = entity;
	}
}

// wrapper: constructs a constant Term so callers can write `entity.asTerm` in UFCS
/// Wraps entity id `entity` as a constant `Term` for use in UFCS expressions like `parent.withArguments(entity.asTerm, y)`.
///
/// Params:
///   entity = Entity identifier.
///
/// Returns: Constant `Term` holding entity id `entity`.
///
/// Examples:
/// ---
/// ecrs.registry.EntityId entity = 4;
/// Term term = entity.asTerm;
/// assert(!term.isVariable);
/// assert(term.constant == 4);
/// ---
Term asTerm(ecrs.registry.EntityId entity) { return Term(entity); }

/// Sentinel arity for `Relation` and `Relates` indicating a growable dynamic array of related entities instead of a fixed-size array.
enum size_t dynamicArity = size_t.max;

/// What a relation's slots hold.
enum Holds {
	entities, /// Slots hold `ecrs.registry.EntityId`s.
	terms, /// Slots hold Datalog `Term`s, which may be variables.
}

/// What a relation's slots hold: `Term` if `holds` is `Holds.terms`, otherwise `ecrs.registry.EntityId`.
///
/// Params:
///   holds = Whether slots hold entities or Datalog terms.
///
/// Examples:
/// ---
/// static assert(is(Slot!(Holds.terms) == Term));
/// static assert(is(Slot!(Holds.entities) == ecrs.registry.EntityId));
/// ---
template Slot(Holds holds) {
	static if (holds == Holds.terms) alias Slot = Term;
	else alias Slot = ecrs.registry.EntityId;
}


// --- relations ---------------------------------------------------------------

/// Mixin that turns any struct into a relation component holding `arity` related entities (or `Term`s when `holds` is `Holds.terms`).
/// Place `mixin Relates!(...)` as the first member of your struct so `ecrs.datalog` can read its `related` field directly and so each struct gets its own distinct component type.
/// Automatically generates `remapEntities`, `contentHash`, and `equal`; for dynamic relations (`arity == dynamicArity`), it also generates `finalize`, `copyTo`, `serialize`, and `deserialize` to manage the underlying `DynamicArray`.
///
/// For fixed-arity relations, you can pass field names (`mixin Relates!("file", "level")`) to generate convenient `@property` accessors for each slot of `related`.
///
/// Params:
///   arity = Fixed arity of the relation, or `dynamicArity` for a growable list.
///   holds = Whether slots hold entities or Datalog terms.
///   names = Relation field names.
///
/// Examples:
/// ---
/// static struct Children { mixin Relates; }
/// static struct Members { mixin Relates; }
/// static assert(ecrs.registry.componentName!Children != ecrs.registry.componentName!Members);
/// Children first, second;
/// scope(exit) first.finalize();
/// scope(exit) second.finalize();
/// assert(fp.dynarray.pushBack(first.related, 1));
/// assert(fp.dynarray.pushBack(second.related, 1));
/// assert(Children.equal(first, second));
/// assert(Children.contentHash(first) == Children.contentHash(second));
///
/// static struct Import { mixin Relates!("file", "level"); }
/// auto i = Import([1, 2]);
/// assert(i.file == 1);
/// assert(i.level == 2);
/// i.level = 3;
/// assert(i.related[1] == 3);
/// ---
mixin template Relates(size_t arity = ecrs.relation.dynamicArity, ecrs.relation.Holds holds = ecrs.relation.Holds.entities, names...) {
	static import ecrs.registry;
	static import ecrs.relation;
	static import fp.algorithms;
	static import fp.dynarray;
	static import fp.lifecycle;

	alias MaybeTerm = ecrs.relation.Slot!holds; /// What each slot holds.
	enum bool holdsTerms = holds == ecrs.relation.Holds.terms; /// Whether slots may hold variables.
	enum bool isDynamic = arity == ecrs.relation.dynamicArity; /// Whether `related` is a dynarray.

	static assert(names.length == 0 || names.length == arity, "name every slot of a fixed relation, or none");

	static if (isDynamic)
		fp.dynarray.DynamicArray!MaybeTerm related; /// The related entities or terms.
	else
		MaybeTerm[arity] related; /// Ditto

	static foreach (i, name; names)
		mixin("@property ref inout(MaybeTerm) " ~ name ~ "() inout return @nogc nothrow { return related[" ~ i.stringof ~ "]; }");

	/// The slots, as a slice.
	///
	/// Params:
	///   self = Relation component instance.
	///
	/// Examples:
	/// ---
	/// ecrs.relation.Relation!2 pair;
	/// pair.related = [1, 2];
	/// assert(ecrs.relation.Relation!2.slots(pair) == [1, 2]);
	/// ---
	static inout(MaybeTerm)[] slots(ref inout typeof(this) self) @nogc nothrow {
		static if (isDynamic) return fp.dynarray.slice(self.related);
		else return self.related[];
	}

	/// The renumbering hook `ecrs.registry.hasRemapEntities` detects: relabels every slot, `remap[old]` being the id `old` becomes.
	///
	/// Params:
	///   self = Relation component instance to remap.
	///   remap = Entity remapping slice.
	///
	/// Examples:
	/// ---
	/// ecrs.relation.Relation!1 next;
	/// next.related[0] = 1;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 3];
	/// ecrs.relation.Relation!1.remapEntities(next, remap[]);
	/// assert(next.related[0] == 3);
	/// ---
	static void remapEntities(ref typeof(this) self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		assert(remap.length == 0 || remap[ecrs.registry.invalidEntity] == ecrs.registry.invalidEntity, "renumbering moves invalid entity");

		foreach (ref slot; slots(self)) {
			static if (holdsTerms) {
				if (!slot.isVariable && slot.constant < remap.length) slot.constant = remap[slot.constant];
			} else {
				if (slot < remap.length) slot = remap[slot];
			}
		}
		ecrs.relation.remapBesides!"related"(self, remap);
	}

	/// The entity traversal hook `ecrs.registry.hasVisitEntities` detects: calls `visitor(entity, userData)` for every entity id in `slots` and every field besides `related`.
	///
	/// Params:
	///   self = Relation component instance to inspect.
	///   visitor = Callback receiving each entity id.
	///   userData = Opaque pointer forwarded to `visitor`.
	///
	/// Examples:
	/// ---
	/// ecrs.relation.Relation!1 next;
	/// next.related[0] = 4;
	/// ecrs.registry.EntityId seen = ecrs.registry.invalidEntity;
	/// static void record(ecrs.registry.EntityId id, void* data) @nogc nothrow { *cast(ecrs.registry.EntityId*) data = id; }
	/// ecrs.relation.Relation!1.visitEntities(next, &record, &seen);
	/// assert(seen == 4);
	/// ---
	static void visitEntities(ref const typeof(this) self, ecrs.registry.EntityVisitor visitor, void* userData) @nogc nothrow {
		assert(visitor !is null, "entity visitor is null");

		foreach (ref slot; slots(self)) {
			static if (holdsTerms) {
				if (!slot.isVariable) visitor(slot.constant, userData);
			} else {
				visitor(slot, userData);
			}
		}
		ecrs.relation.visitBesides!"related"(self, visitor, userData);
	}

	/// Hashes the slots, a variable by its `variableId` and an entity by its id, so equal relations hash alike whatever their storage.
	///
	/// Params:
	///   self = Relation component instance to hash.
	///
	/// Returns: The hash, equal for relations that are `equal`.
	///
	/// Examples:
	/// ---
	/// ecrs.relation.Relation!1 first, second;
	/// first.related[0] = second.related[0] = 4;
	/// assert(ecrs.relation.Relation!1.contentHash(first) == ecrs.relation.Relation!1.contentHash(second));
	/// ---
	static size_t contentHash(ref const typeof(this) self) @nogc nothrow {
		static if (holdsTerms) {
			ulong running = fp.algorithms.chainStart;
			foreach (ref slot; slots(self)) {
				immutable size_t[2] word = [slot.isVariable, slot.isVariable ? slot.variableId : slot.constant];
				running = fp.algorithms.combine(running, fp.algorithms.hashShortBytes(word[]));
			}
			return ecrs.relation.hashBesides!"related"(cast(size_t) running, self);
		} else return ecrs.relation.hashBesides!"related"(cast(size_t) fp.algorithms.hashShortBytes(slots(self)), self);
	}

	/// Whether `left` and `right` hold the same slots in the same order.
	///
	/// Params:
	///   left = First relation component to compare.
	///   right = Second relation component to compare.
	///
	/// Returns: True if the slots match.
	///
	/// Examples:
	/// ---
	/// ecrs.relation.Relation!1 first, second;
	/// first.related[0] = 4;
	/// assert(!ecrs.relation.Relation!1.equal(first, second));
	/// second.related[0] = 4;
	/// assert(ecrs.relation.Relation!1.equal(first, second));
	/// ---
	static bool equal(ref const typeof(this) left, ref const typeof(this) right) @nogc nothrow {
		auto leftSlots = slots(left), rightSlots = slots(right);
		if (leftSlots.length != rightSlots.length) return false;
		foreach (i; 0 .. leftSlots.length) {
			static if (holdsTerms) {
				if (leftSlots[i].isVariable != rightSlots[i].isVariable) return false;
				if (leftSlots[i].isVariable ? leftSlots[i].variableId != rightSlots[i].variableId : leftSlots[i].constant != rightSlots[i].constant) return false;
			} else {
				if (leftSlots[i] != rightSlots[i]) return false;
			}
		}
		return ecrs.relation.equalBesides!"related"(left, right);
	}

	static if (isDynamic) {
		/// Ends the lifetime, as `fp.lifecycle` defines it, by freeing `related`.
		/// Safe on an empty relation.
		///
		/// Examples:
		/// ---
		/// ecrs.relation.Relation!(ecrs.relation.dynamicArity) many;
		/// assert(fp.dynarray.pushBack(many.related, 1));
		/// many.finalize();
		/// assert(many.related.isNull);
		/// many.finalize();
		/// ---
		void finalize() @nogc nothrow {
			assert(related.isNull || fp.dynarray.valid(related), "related entities are not a dynarray");

			fp.dynarray.free(related);
			ecrs.relation.endLifetimeBesides!"related"(this);

			assert(related.isNull, "related not cleared on finalize");
		}

		/// Copies into the empty `destination`, as `fp.lifecycle` defines it, giving it a dynarray of its own.
		///
		/// Params:
		///   destination = Empty relation receiving its own copy of the slots.
		///
		/// Returns: False if an allocation was refused, leaving `destination` empty.
		///
		/// Examples:
		/// ---
		/// ecrs.relation.Relation!(ecrs.relation.dynamicArity) original, copy;
		/// assert(fp.dynarray.pushBack(original.related, 1));
		/// assert(original.copyTo(copy));
		/// assert(copy.related.ptr !is original.related.ptr);
		/// assert(copy.related[0] == 1);
		/// copy.finalize();
		/// original.finalize();
		/// ---
		bool copyTo(ref typeof(this) destination) @nogc nothrow {
			assert(&destination !is &this, "copying relation onto itself");

			destination.related = fp.dynarray.clone(related);
			// `clone` gives null for a null source too, so only a non-null source can have been refused.
			if (!related.isNull && destination.related.isNull) return false;
			assert(fp.dynarray.size(destination.related) == fp.dynarray.size(related), "copy has different slot count");
			if (ecrs.relation.copyBesides!"related"(destination, this)) return true;
			fp.dynarray.free(destination.related);
			return false;
		}

		/// The encoding hooks `ecrs.registry.hasSerialize` detects: the slot count, the slots' bytes, then the other fields as `serializeBesides` writes them, declared when `encodableBesides` holds.
		///
		/// Params:
		///   self = Relation to encode.
		///   out_ = Buffer the encoding is appended to.
		///
		/// Returns: False if allocation fails.
		///
		/// Examples:
		/// ---
		/// alias Many = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
		/// Many many, copy;
		/// assert(fp.dynarray.pushBack(many.related, ecrs.registry.EntityId(7)));
		/// fp.dynarray.DynamicArray!ubyte bytes;
		/// assert(Many.serialize(many, bytes));
		/// const(ubyte)[] data = fp.dynarray.slice(bytes);
		/// assert(Many.deserialize(copy, data));
		/// assert(data.length == 0);
		/// assert(copy.related[0] == 7);
		/// fp.dynarray.free(bytes);
		/// copy.finalize();
		/// many.finalize();
		/// ---
		static bool serialize()(const ref typeof(this) self, ref fp.dynarray.DynamicArray!ubyte out_) @trusted @nogc nothrow if (ecrs.relation.encodableBesides!("related", typeof(this))) {
			immutable ulong count = fp.dynarray.size(self.related);
			immutable before = fp.dynarray.size(out_);
			immutable written = fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &count)[0 .. count.sizeof])
				&& fp.dynarray.concatenate(out_, (cast(const(ubyte)*) self.related.ptr)[0 .. cast(size_t) count * MaybeTerm.sizeof])
				&& ecrs.relation.serializeBesides!"related"(self, out_);

			assert(!written || fp.dynarray.size(out_) >= before + count.sizeof + cast(size_t) count * MaybeTerm.sizeof, "encoding shorter than entities");
			return written;
		}

		/// Ditto, reading what `serialize` wrote into the empty `self` and advancing `data` past it.
		/// Returns false if `data` is too short or allocation fails, leaving `self` empty and `data` as it was.
		///
		/// Examples:
		/// ---
		/// alias Many = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
		/// Many many;
		/// static immutable ubyte[2] bytes = [1, 0];
		/// const(ubyte)[] truncated = bytes[];
		/// assert(!Many.deserialize(many, truncated));
		/// assert(many.related.isNull);
		/// assert(truncated.length == 2);
		/// ---
		static bool deserialize()(ref typeof(this) self, ref const(ubyte)[] data) @trusted @nogc nothrow if (ecrs.relation.encodableBesides!("related", typeof(this))) {
			ulong count;
			if (data.length < count.sizeof) return false;
			fp.lifecycle.copy((cast(ubyte*) &count)[0 .. count.sizeof], data[0 .. count.sizeof]);
			if (count > (data.length - count.sizeof) / MaybeTerm.sizeof) return false;
			immutable bytes = cast(size_t) count * MaybeTerm.sizeof;
			if (count > 0) {
				if (fp.dynarray.growToSize(self.related, cast(size_t) count) is null) return false;
				fp.lifecycle.copy((cast(ubyte*) self.related.ptr)[0 .. bytes], data[count.sizeof .. count.sizeof + bytes]);
			}
			auto rest = data[count.sizeof + bytes .. $];
			assert(fp.dynarray.size(self.related) == count, "decoded different slot count than encoded");
			if (!ecrs.relation.deserializeBesides!"related"(self, rest)) {
				self.finalize();
				return false;
			}
			assert(rest.length <= data.length - count.sizeof - bytes, "decoding read backwards");
			data = rest;
			return true;
		}
	}
}

/// A fixed entity relation whose slots are named by `names`, one field per slot; see the general `Relates`.
///
/// Params:
///   names = Relation field names.
///
/// Examples:
/// ---
/// static struct Edge { mixin Relates!("from", "to"); }
/// auto edge = Edge([4, 5]);
/// assert(edge.from == 4);
/// assert(edge.to == 5);
/// assert(ecrs.registry.shapeFor!Edge == ecrs.registry.RelationShape(2, false));
/// ---
mixin template Relates(names...) if (names.length > 0 && is(typeof(names[0]) : string)) {
	static import ecrs.relation;
	mixin ecrs.relation.Relates!(names.length, ecrs.relation.Holds.entities, names);
}

/// Standalone relation component holding `arity` related entities (or `Term`s when `holds` is `Holds.terms`).
/// Prefer defining your own struct with `mixin Relates!(...)` when you need multiple distinct relation components of the same arity.
///
/// Params:
///   arity = Fixed arity of the relation, or `dynamicArity` for a growable list.
///   holds = Whether slots hold entities or Datalog terms.
///
/// Examples:
/// ---
/// Relation!2 pair;
/// pair.related = [1, 2];
/// immutable ecrs.registry.EntityId[3] remap = [0, 2, 1];
/// Relation!2.remapEntities(pair, remap[]);
/// assert(pair.related == [2, 1]);
///
/// Relation!dynamicArity many;
/// assert(fp.dynarray.pushBack(many.related, 1));
/// many.finalize();
/// assert(many.related.isNull);
/// ---
struct Relation(size_t arity = dynamicArity, Holds holds = Holds.entities) {
	mixin Relates!(arity, holds);
}

// bounded: the nesting of `T`'s fields and elements, at compile time
/// Updates every entity id inside `value` in place using `remap` (`remap[oldId]` is the new id).
/// Calls `T.remapEntities` if defined; otherwise recurses into every struct field and static array element automatically.
///
/// Params:
///   value = Value whose nested entity ids are remapped in place.
///   remap = Entity remapping slice.
///
/// Examples:
/// ---
/// static struct Owner { mixin Relates!"owner"; }
/// static struct Entry { Owner by; Relation!1 target; int weight; }
/// Entry entry;
/// entry.by.owner = 1;
/// entry.target.related[0] = 2;
/// immutable ecrs.registry.EntityId[3] remap = [0, 2, 1];
/// remapHeldIds(entry, remap[]);
/// assert(entry.by.owner == 2);
/// assert(entry.target.related[0] == 1);
/// ---
void remapHeldIds(T)(ref T value, const(ecrs.registry.EntityId)[] remap) {
	assert(remap.length == 0 || remap[ecrs.registry.invalidEntity] == ecrs.registry.invalidEntity, "renumbering moves invalid entity");

	static if (ecrs.registry.hasRemapEntities!T) T.remapEntities(value, remap);
	else static if (is(T == struct)) {
		static foreach (i; 0 .. T.tupleof.length) remapHeldIds(value.tupleof[i], remap);
	} else static if (__traits(isStaticArray, T)) {
		foreach (ref element; value) remapHeldIds(element, remap);
	}
}

// bounded: the nesting of `T`'s fields and elements, at compile time
/// Reports every entity id inside `value` to `visitor(id, userData)`.
/// Calls `T.visitEntities` if defined; otherwise recurses into every struct field and static array element automatically.
///
/// Params:
///   value = Value whose nested entity ids are visited.
///   visitor = Callback receiving each entity id.
///   userData = Opaque pointer forwarded to `visitor`.
///
/// Examples:
/// ---
/// static struct Owner { mixin Relates!"owner"; }
/// static struct Entry { Owner by; int weight; }
/// Entry entry;
/// entry.by.owner = 7;
/// ecrs.registry.EntityId seen = ecrs.registry.invalidEntity;
/// static void record(ecrs.registry.EntityId id, void* data) @nogc nothrow { *cast(ecrs.registry.EntityId*) data = id; }
/// visitHeldIds(entry, &record, &seen);
/// assert(seen == 7);
/// ---
void visitHeldIds(T)(ref const T value, ecrs.registry.EntityVisitor visitor, void* userData) {
	assert(visitor !is null, "entity visitor is null");

	static if (ecrs.registry.hasVisitEntities!T) T.visitEntities(value, visitor, userData);
	else static if (is(T == struct)) {
		static foreach (i; 0 .. T.tupleof.length) visitHeldIds(value.tupleof[i], visitor, userData);
	} else static if (__traits(isStaticArray, T)) {
		foreach (ref element; value) visitHeldIds(element, visitor, userData);
	}
}

/// Mixin that adds a growable `DynamicArray!E` named `field` (default `"items"`) along with automatic `remapEntities`, `contentHash`, `equal`, `finalize`, and `copyTo` hooks.
/// Use this for components that own a list of structs containing entity ids (such as `Relates` fields) so entity renumbering, cleanup, and copying happen automatically.
///
/// Params:
///   E = Element type stored in the growable relation list.
///   field = Member name for the underlying `DynamicArray!E` field.
///
/// Examples:
/// ---
/// static struct Edge { mixin Relates!("from", "to"); }
/// static struct Edges { mixin RelatesEach!Edge; }
/// Edges graph;
/// scope(exit) graph.finalize();
/// assert(fp.dynarray.pushBack(graph.items, Edge([1, 2])));
/// immutable ecrs.registry.EntityId[3] remap = [0, 2, 1];
/// Edges.remapEntities(graph, remap[]);
/// assert(graph.items[0].from == 2);
/// assert(graph.items[0].to == 1);
/// ---
mixin template RelatesEach(E, string field = "items") {
	static import ecrs.registry;
	static import ecrs.relation;
	static import fp.algorithms;
	static import fp.dynarray;
	static import fp.lifecycle;

	mixin("fp.dynarray.DynamicArray!E " ~ field ~ "; /// The elements, in order.");

	/// The renumbering hook `ecrs.registry.hasRemapEntities` detects: relabels every id every element holds.
	///
	/// Params:
	///   self = Relation list component instance to remap.
	///   remap = Entity remapping slice.
	///
	/// Examples:
	/// ---
	/// static struct Owners { mixin ecrs.relation.RelatesEach!(ecrs.relation.Relation!1); }
	/// Owners list;
	/// scope(exit) list.finalize();
	/// assert(fp.dynarray.pushBack(list.items, ecrs.relation.Relation!1([1])));
	/// immutable ecrs.registry.EntityId[2] remap = [0, 5];
	/// Owners.remapEntities(list, remap[]);
	/// assert(list.items[0].related[0] == 5);
	/// ---
	static void remapEntities(ref typeof(this) self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		assert(remap.length == 0 || remap[ecrs.registry.invalidEntity] == ecrs.registry.invalidEntity, "renumbering moves invalid entity");

		foreach (ref element; fp.dynarray.slice(__traits(getMember, self, field))) ecrs.relation.remapHeldIds(element, remap);
		ecrs.relation.remapBesides!field(self, remap);
	}

	/// The entity traversal hook `ecrs.registry.hasVisitEntities` detects: reports every entity id every element and every field besides `field` holds.
	///
	/// Params:
	///   self = Relation list component instance to inspect.
	///   visitor = Callback receiving each entity id.
	///   userData = Opaque pointer forwarded to `visitor`.
	///
	/// Examples:
	/// ---
	/// static struct Owners { mixin ecrs.relation.RelatesEach!(ecrs.relation.Relation!1); }
	/// Owners list;
	/// scope(exit) list.finalize();
	/// assert(fp.dynarray.pushBack(list.items, ecrs.relation.Relation!1([6])));
	/// ecrs.registry.EntityId seen = ecrs.registry.invalidEntity;
	/// static void record(ecrs.registry.EntityId id, void* data) @nogc nothrow { *cast(ecrs.registry.EntityId*) data = id; }
	/// Owners.visitEntities(list, &record, &seen);
	/// assert(seen == 6);
	/// ---
	static void visitEntities(ref const typeof(this) self, ecrs.registry.EntityVisitor visitor, void* userData) @nogc nothrow {
		assert(visitor !is null, "entity visitor is null");

		foreach (ref element; fp.dynarray.slice(__traits(getMember, self, field))) ecrs.relation.visitHeldIds(element, visitor, userData);
		ecrs.relation.visitBesides!field(self, visitor, userData);
	}

	/// Hashes the elements in order, each through `fp.lifecycle.contentHash`.
	///
	/// Params:
	///   self = Relation list component instance to hash.
	///
	/// Returns: The hash, equal for lists that are `equal`.
	///
	/// Examples:
	/// ---
	/// static struct Owners { mixin ecrs.relation.RelatesEach!(ecrs.relation.Relation!1); }
	/// Owners first, second;
	/// assert(Owners.contentHash(first) == Owners.contentHash(second));
	/// ---
	static size_t contentHash(ref const typeof(this) self) @nogc nothrow {
		ulong running = fp.algorithms.chainStart;
		foreach (ref element; fp.dynarray.slice(__traits(getMember, self, field))) running = fp.algorithms.combine(running, fp.lifecycle.contentHash(element));
		return ecrs.relation.hashBesides!field(cast(size_t) running, self);
	}

	/// Whether `left` and `right` hold equal elements, by `fp.lifecycle.equal`, in the same order.
	///
	/// Params:
	///   left = First relation list component to compare.
	///   right = Second relation list component to compare.
	///
	/// Returns: True if the elements match.
	///
	/// Examples:
	/// ---
	/// static struct Owners { mixin ecrs.relation.RelatesEach!(ecrs.relation.Relation!1); }
	/// Owners first, second;
	/// scope(exit) first.finalize();
	/// assert(Owners.equal(first, second));
	/// assert(fp.dynarray.pushBack(first.items, ecrs.relation.Relation!1([1])));
	/// assert(!Owners.equal(first, second));
	/// ---
	static bool equal(ref const typeof(this) left, ref const typeof(this) right) @nogc nothrow {
		auto leftElements = fp.dynarray.slice(__traits(getMember, left, field)), rightElements = fp.dynarray.slice(__traits(getMember, right, field));
		if (leftElements.length != rightElements.length) return false;
		foreach (i; 0 .. leftElements.length)
			if (!fp.lifecycle.equal(leftElements[i], rightElements[i])) return false;
		return ecrs.relation.equalBesides!field(left, right);
	}

	/// Ends the lifetime, as `fp.lifecycle` defines it: ends every element's and frees the list.
	/// Safe on an empty list.
	///
	/// Examples:
	/// ---
	/// static struct Owners { mixin ecrs.relation.RelatesEach!(ecrs.relation.Relation!1); }
	/// Owners list;
	/// assert(fp.dynarray.pushBack(list.items, ecrs.relation.Relation!1([1])));
	/// list.finalize();
	/// assert(list.items.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(__traits(getMember, this, field));
		ecrs.relation.endLifetimeBesides!field(this);

		assert(__traits(getMember, this, field).isNull, "list not cleared on finalize");
	}

	/// Copies into the empty `destination`, as `fp.lifecycle` defines it, copying each element.
	///
	/// Params:
	///   destination = Empty destination component receiving the copied elements.
	///
	/// Returns: False if an allocation was refused, leaving `destination` empty.
	///
	/// Examples:
	/// ---
	/// static struct Owners { mixin ecrs.relation.RelatesEach!(ecrs.relation.Relation!1); }
	/// Owners list, copy;
	/// scope(exit) list.finalize();
	/// scope(exit) copy.finalize();
	/// assert(fp.dynarray.pushBack(list.items, ecrs.relation.Relation!1([1])));
	/// assert(list.copyTo(copy));
	/// assert(copy.items.ptr !is list.items.ptr);
	/// assert(copy.items[0].related[0] == 1);
	/// ---
	bool copyTo(ref typeof(this) destination) @nogc nothrow {
		assert(&destination !is &this, "copying onto itself");

		__traits(getMember, destination, field) = fp.dynarray.clone(__traits(getMember, this, field));
		// `clone` gives null for a null source too, so only a non-null source can have been refused.
		if (!__traits(getMember, this, field).isNull && __traits(getMember, destination, field).isNull) return false;
		assert(fp.dynarray.size(__traits(getMember, destination, field)) == fp.dynarray.size(__traits(getMember, this, field)), "copy has different element count");
		if (ecrs.relation.copyBesides!field(destination, this)) return true;
		fp.dynarray.free(__traits(getMember, destination, field));
		return false;
	}

	/// The encoding hooks `ecrs.registry.hasSerialize` detects: the element count, each element, then the fields besides `field`, declared when both `E` and the remaining fields are encodable.
	///
	/// Params:
	///   self = Relation list to encode.
	///   out_ = Buffer the encoding is appended to.
	///
	/// Returns: False if allocation fails.
	///
	/// Examples:
	/// ---
	/// static struct Owners { mixin ecrs.relation.RelatesEach!(ecrs.relation.Relation!1); }
	/// Owners list, copy;
	/// scope(exit) list.finalize();
	/// scope(exit) copy.finalize();
	/// assert(fp.dynarray.pushBack(list.items, ecrs.relation.Relation!1([7])));
	/// fp.dynarray.DynamicArray!ubyte bytes;
	/// scope(exit) fp.dynarray.free(bytes);
	/// assert(Owners.serialize(list, bytes));
	/// const(ubyte)[] data = fp.dynarray.slice(bytes);
	/// assert(Owners.deserialize(copy, data));
	/// assert(data.length == 0);
	/// assert(copy.items[0].related[0] == 7);
	/// ---
	static bool serialize()(const ref typeof(this) self, ref fp.dynarray.DynamicArray!ubyte out_) @trusted @nogc nothrow
		if ((ecrs.registry.hasSerialize!E || fp.lifecycle.isBitMoveable!E) && ecrs.relation.encodableBesides!(field, typeof(this)))
	{
		auto items = fp.dynarray.slice(__traits(getMember, self, field));
		immutable ulong count = items.length;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &count)[0 .. count.sizeof])) return false;
		static if (ecrs.registry.hasSerialize!E) {
			foreach (ref element; items)
				if (!E.serialize(element, out_)) return false;
		} else {
			if (count > 0 && !fp.dynarray.concatenate(out_, (cast(const(ubyte)*) items.ptr)[0 .. cast(size_t) count * E.sizeof])) return false;
		}
		return ecrs.relation.serializeBesides!field(self, out_);
	}

	/// Ditto, reading what `serialize` wrote into the empty `self` and advancing `data` past it.
	/// Returns false if `data` is malformed or allocation fails, leaving `self` empty and `data` unchanged.
	///
	/// Params:
	///   self = Empty relation list to decode into.
	///   data = Input byte slice advanced past the consumed bytes.
	///
	/// Returns: True on success, or false if `data` is malformed or allocation failed.
	///
	/// Examples:
	/// ---
	/// static struct Owners { mixin ecrs.relation.RelatesEach!(ecrs.relation.Relation!1); }
	/// Owners list;
	/// static immutable ubyte[2] bytes = [1, 0];
	/// const(ubyte)[] truncated = bytes[];
	/// assert(!Owners.deserialize(list, truncated));
	/// assert(list.items.isNull);
	/// assert(truncated.length == 2);
	/// ---
	static bool deserialize()(ref typeof(this) self, ref const(ubyte)[] data) @trusted @nogc nothrow
		if ((ecrs.registry.hasSerialize!E || fp.lifecycle.isBitMoveable!E) && ecrs.relation.encodableBesides!(field, typeof(this)))
	{
		ulong count;
		if (data.length < count.sizeof) return false;
		fp.lifecycle.copy((cast(ubyte*) &count)[0 .. count.sizeof], data[0 .. count.sizeof]);
		auto rest = data[count.sizeof .. $];
		static if (ecrs.registry.hasSerialize!E) {
			if (count > rest.length) return false;
			foreach (_; 0 .. cast(size_t) count) {
				E element;
				if (!E.deserialize(element, rest) || !fp.dynarray.pushBack(__traits(getMember, self, field), element)) {
					fp.lifecycle.endLifetime(element);
					self.finalize();
					return false;
				}
			}
		} else {
			if (count > rest.length / E.sizeof) return false;
			immutable bytes = cast(size_t) count * E.sizeof;
			if (count > 0) {
				if (fp.dynarray.growToSize(__traits(getMember, self, field), cast(size_t) count) is null) return false;
				fp.lifecycle.copy((cast(ubyte*) __traits(getMember, self, field).ptr)[0 .. bytes], rest[0 .. bytes]);
			}
			rest = rest[bytes .. $];
		}
		if (!ecrs.relation.deserializeBesides!field(self, rest)) {
			self.finalize();
			return false;
		}
		data = rest;
		return true;
	}
}



// --- the fields besides a relation's own ------------------------------------

// Hooks `Relates` or `RelatesEach` declare cover the whole struct, as `fp.lifecycle` reads them; the `*Besides` helpers cover the fields beyond the mixin's `skip`.

/// Whether `left` and `right` agree on every field of `T` but `skip`, each compared through `fp.lifecycle.equal`: what `Relates` and `RelatesEach` compare besides their own field, so a struct mixing one in compares whole.
/// It cannot fail.
///
/// Params:
///   skip = Name of the field to leave out.
///   left = First struct value to compare.
///   right = Second struct value to compare.
///
/// Returns: True if every field except `skip` compares equal.
///
/// Examples:
/// ---
/// static struct Weighted { mixin Relates!"to"; int weight; }
/// assert(equalBesides!"related"(Weighted([1], 2), Weighted([3], 2)));
/// assert(!equalBesides!"related"(Weighted([1], 2), Weighted([1], 4)));
/// ---
bool equalBesides(string skip, T)(auto ref const T left, auto ref const T right) {
	static foreach (i; 0 .. T.tupleof.length)
		static if (__traits(identifier, T.tupleof[i]) != skip)
			if (!fp.lifecycle.equal(left.tupleof[i], right.tupleof[i])) return false;
	return true;
}

/// `running` chained with the `fp.lifecycle.contentHash` of every field of `T` but `skip`, or `running` itself if there is none, so a relation of ids alone hashes as its slots do.
/// It cannot fail.
///
/// Params:
///   skip = Name of the field to leave out.
///   running = Running hash value to chain into.
///   value = Struct whose remaining fields are hashed.
///
/// Returns: Combined hash of `running` and every field of `value` except `skip`.
///
/// Examples:
/// ---
/// static struct Weighted { mixin Relates!"to"; int weight; }
/// assert(hashBesides!"related"(7, Weighted([1], 2)) == hashBesides!"related"(7, Weighted([3], 2)));
/// assert(hashBesides!"related"(7, Relation!1([1])) == 7);
/// ---
size_t hashBesides(string skip, T)(size_t running, auto ref const T value) {
	static foreach (i; 0 .. T.tupleof.length)
		static if (__traits(identifier, T.tupleof[i]) != skip)
			running = cast(size_t) fp.algorithms.combine(running, fp.lifecycle.contentHash(value.tupleof[i]));
	return running;
}

/// Ends the lifetime of every field of `T` but `skip`, through `fp.lifecycle.endLifetime`.
///
/// Params:
///   skip = Name of the field to leave out.
///   value = Struct whose fields other than `skip` are finalized.
///
/// Examples:
/// ---
/// static import fp.string;
/// static struct Named { mixin Relates; fp.lifecycle.Owned!char name; }
/// Named named;
/// named.name = fp.lifecycle.Owned!char(fp.string.clone("x").get.ptr);
/// endLifetimeBesides!"related"(named);
/// assert(named.name.pointer is null);
/// ---
void endLifetimeBesides(string skip, T)(ref T value) {
	static foreach (i; 0 .. T.tupleof.length)
		static if (__traits(identifier, T.tupleof[i]) != skip)
			fp.lifecycle.endLifetime(value.tupleof[i]);
}

/// Copies every field of `T` but `skip` from `source` into the empty `destination`, through `fp.lifecycle.copyInto`.
///
/// Returns false if a field's copy was refused, leaving every field of `destination` but `skip` empty again and `skip` untouched.
///
/// Params:
///   skip = Name of the field to leave out.
///   destination = Empty destination struct receiving copied fields.
///   source = Source struct whose fields other than `skip` are copied.
///
/// Returns: True if every copied field succeeded, or false on allocation refusal.
///
/// Examples:
/// ---
/// static struct Weighted { mixin Relates; int weight; }
/// Weighted source, destination;
/// source.weight = 3;
/// assert(copyBesides!"related"(destination, source));
/// assert(destination.weight == 3);
/// ---
bool copyBesides(string skip, T)(ref T destination, ref T source) {
	assert(&destination !is &source, "copying onto self");

	static foreach (i; 0 .. T.tupleof.length)
		static if (__traits(identifier, T.tupleof[i]) != skip)
			if (!fp.lifecycle.copyInto(destination.tupleof[i], source.tupleof[i])) {
				static foreach (earlier; 0 .. i)
					static if (__traits(identifier, T.tupleof[earlier]) != skip)
						fp.lifecycle.endLifetime(destination.tupleof[earlier]);
				return false;
			}
	return true;
}

/// Relabels the entity ids every field of `T` but `skip` holds, through `remapHeldIds`.
///
/// Params:
///   skip = Name of the field to leave out.
///   value = Struct whose fields other than `skip` have their entity ids remapped.
///   remap = Entity remapping slice.
///
/// Examples:
/// ---
/// static struct Pair { mixin Relates; Relation!1 other; }
/// Pair pair;
/// pair.other.related[0] = 1;
/// immutable ecrs.registry.EntityId[2] remap = [0, 5];
/// remapBesides!"related"(pair, remap[]);
/// assert(pair.other.related[0] == 5);
/// ---
void remapBesides(string skip, T)(ref T value, const(ecrs.registry.EntityId)[] remap) {
	assert(remap.length == 0 || remap[ecrs.registry.invalidEntity] == ecrs.registry.invalidEntity, "renumbering moves invalid entity");

	static foreach (i; 0 .. T.tupleof.length)
		static if (__traits(identifier, T.tupleof[i]) != skip)
			remapHeldIds(value.tupleof[i], remap);
}

/// Visits every entity id every field of `T` but `skip` holds, through `visitHeldIds`.
///
/// Params:
///   skip = Name of the field to leave out.
///   value = Struct whose fields other than `skip` are visited.
///   visitor = Callback receiving each entity id.
///   userData = Opaque pointer forwarded to `visitor`.
///
/// Examples:
/// ---
/// static struct Pair { mixin Relates; Relation!1 other; }
/// Pair pair;
/// pair.other.related[0] = 5;
/// ecrs.registry.EntityId seen = ecrs.registry.invalidEntity;
/// static void record(ecrs.registry.EntityId id, void* data) @nogc nothrow { *cast(ecrs.registry.EntityId*) data = id; }
/// visitBesides!"related"(pair, &record, &seen);
/// assert(seen == 5);
/// ---
void visitBesides(string skip, T)(ref const T value, ecrs.registry.EntityVisitor visitor, void* userData) {
	assert(visitor !is null, "entity visitor is null");

	static foreach (i; 0 .. T.tupleof.length)
		static if (__traits(identifier, T.tupleof[i]) != skip)
			visitHeldIds(value.tupleof[i], visitor, userData);
}

/// Whether every field of `T` but `skip` can be encoded: it has encoding hooks of its own, as `ecrs.registry.hasSerialize` detects, or its lifetime is its bytes.
/// A dynamic `Relates` declares its encoding hooks only then.
///
/// Params:
///   skip = Name of the field to leave out.
///   T = Struct type to inspect.
///
/// Examples:
/// ---
/// static struct Weighted { mixin Relates; int weight; }
/// static struct Named { mixin Relates; fp.lifecycle.Owned!char name; }
/// static assert(encodableBesides!("related", Weighted));
/// static assert(!encodableBesides!("related", Named));
/// static assert(ecrs.registry.hasSerialize!Weighted);
/// static assert(!ecrs.registry.hasSerialize!Named);
/// ---
template encodableBesides(string skip, T) {
	enum bool encodableBesides = () {
		bool encodable = true;
		static foreach (i; 0 .. T.tupleof.length)
			static if (__traits(identifier, T.tupleof[i]) != skip)
				encodable = encodable && (ecrs.registry.hasSerialize!(typeof(T.tupleof[i])) || fp.lifecycle.isBitMoveable!(typeof(T.tupleof[i])));
		return encodable;
	}();
}

/// Appends the encoding of every field of `T` but `skip` to `out_`: a field's own encoding hooks if it has them, as `ecrs.registry.hasSerialize` detects, otherwise its bytes, which a field that owns memory without such hooks cannot be.
/// Returns false if allocation fails, leaving `out_` longer by what was written.
///
/// Params:
///   skip = Name of the field to leave out.
///   value = Struct whose fields other than `skip` are serialized.
///   out_ = Output buffer.
///
/// Returns: True on success, or false if allocation failed.
///
/// Examples:
/// ---
/// static struct Weighted { mixin Relates; int weight; }
/// Weighted weighted;
/// weighted.weight = 9;
/// fp.dynarray.DynamicArray!ubyte bytes;
/// scope(exit) fp.dynarray.free(bytes);
/// assert(serializeBesides!"related"(weighted, bytes));
/// assert(fp.dynarray.size(bytes) == int.sizeof);
/// ---
bool serializeBesides(string skip, T)(ref const T value, ref fp.dynarray.DynamicArray!ubyte out_) @trusted {
	assert(out_.isNull || out_.valid, "encoding into non-dynarray");

	immutable before = out_.size;
	static foreach (i; 0 .. T.tupleof.length)
		static if (__traits(identifier, T.tupleof[i]) != skip) {{
			alias Field = typeof(T.tupleof[i]);
			static if (ecrs.registry.hasSerialize!Field) {
				if (!Field.serialize(value.tupleof[i], out_)) return false;
			} else {
				static assert(fp.lifecycle.isBitMoveable!Field, T.stringof ~ "." ~ __traits(identifier, T.tupleof[i]) ~ " owns memory, so give it encoding hooks of its own");
				if (!out_.concatenate((cast(const(ubyte)*) &value.tupleof[i])[0 .. Field.sizeof])) return false;
			}
		}}

	assert(out_.size >= before, "encoding shrank output");
	return true;
}

/// Ditto, reading what `serializeBesides` wrote into `value`'s fields besides `skip`, which must be empty, and advancing `data` past it.
/// Returns false if `data` is too short or allocation fails, leaving `data` as it was and the fields it read to be ended with `endLifetimeBesides`.
///
/// Params:
///   skip = Name of the field to leave out.
///   value = Empty struct whose fields other than `skip` are deserialized into.
///   data = Input byte slice advanced past the consumed bytes.
///
/// Returns: True on success, or false if `data` is truncated or allocation failed.
///
/// Examples:
/// ---
/// static struct Weighted { mixin Relates; int weight; }
/// static immutable ubyte[4] bytes = [9, 0, 0, 0];
/// const(ubyte)[] data = bytes[];
/// Weighted weighted;
/// assert(deserializeBesides!"related"(weighted, data));
/// assert(data.length == 0);
/// version(LittleEndian) assert(weighted.weight == 9);
/// ---
bool deserializeBesides(string skip, T)(ref T value, ref const(ubyte)[] data) @trusted {
	assert(data.ptr !is null || data.length == 0, "data with length but no bytes");

	auto rest = data;
	static foreach (i; 0 .. T.tupleof.length)
		static if (__traits(identifier, T.tupleof[i]) != skip) {{
			alias Field = typeof(T.tupleof[i]);
			static if (ecrs.registry.hasSerialize!Field) {
				if (!Field.deserialize(value.tupleof[i], rest)) return false;
			} else {
				if (rest.length < Field.sizeof) return false;
				fp.lifecycle.copy((cast(ubyte*) &value.tupleof[i])[0 .. Field.sizeof], rest[0 .. Field.sizeof]);
				rest = rest[Field.sizeof .. $];
			}
		}}
	assert(rest.length <= data.length, "decoding read past data");
	data = rest;
	return true;
}


@system unittest {
	// Remapping fixed and dynamic relations of entities.
	alias Fixed = Relation!3;
	static assert(ecrs.registry.hasRemapEntities!Fixed, "fixed-arity relation exposes remapEntities hook");
	Fixed fixed;
	fixed.related = [1, 2, 3];
	immutable ecrs.registry.EntityId[6] remap = [0, 5, 2, 3, 4, 1];
	Fixed.remapEntities(fixed, remap[]);
	assert(fixed.related == [5, 2, 3], "remapping a fixed relation relabels each slot");

	alias Dynamic = Relation!(dynamicArity, Holds.entities);
	static assert(is(Dynamic.MaybeTerm == ecrs.registry.EntityId), "entity-only dynamic relation stores EntityId slots");
	Dynamic dynamic;
	assert(fp.dynarray.pushBack(dynamic.related, ecrs.registry.EntityId(1)), "first entity appended");
	assert(fp.dynarray.pushBack(dynamic.related, ecrs.registry.EntityId(2)), "second entity appended");
	scope(exit) dynamic.finalize();
	immutable ecrs.registry.EntityId[3] shortRemap = [0, 1, 9];
	Dynamic.remapEntities(dynamic, shortRemap[]);
	assert(dynamic.related[0] == 1, "an id the remap maps to itself stays");
	assert(dynamic.related[1] == 9, "a remapped id is relabelled");
}

@system unittest {
	// Remapping terms relabels every entity in one pass, leaves variables alone, and keeps an id past the remap's end.
	alias TermRelation = Relation!(4, Holds.terms);
	static assert(ecrs.registry.hasRemapEntities!TermRelation, "term relation exposes remapEntities hook");

	TermRelation relation;
	relation.related[0] = Term();
	relation.related[1] = ecrs.registry.EntityId(1).asTerm;
	relation.related[2] = Term(ecrs.registry.EntityId(3));
	relation.related[3] = Term(ecrs.registry.EntityId(9));
	assert(!relation.related[1].isVariable, "asTerm makes an entity term");
	assert(relation.related[1].constant == 1, "asTerm keeps the entity");

	immutable ecrs.registry.EntityId[4] remap = [0, 3, 1, 2];
	TermRelation.remapEntities(relation, remap[]);
	assert(relation.related[0].isVariable, "remapping leaves a variable alone");
	assert(relation.related[1].constant == 3, "remapping relabels the first entity term");
	assert(relation.related[2].constant == 2, "remapping relabels the second entity term");
	assert(relation.related[3].constant == 9, "an id past the remap's end stays");
}

@system unittest {
	// Only a dynamic relation owns memory, so only it declares a lifetime; its copies own their own dynarrays.
	static import fp.testing;
	alias Dynamic = Relation!(dynamicArity, Holds.entities);
	static assert(!fp.lifecycle.isBitMoveable!Dynamic, "dynamic relation is not bit-moveable");
	static assert(fp.lifecycle.isBitMoveable!(Relation!3), "fixed-arity relation is bit-moveable");

	Dynamic original, copy;
	assert(fp.dynarray.pushBack(original.related, ecrs.registry.EntityId(1)), "entity appended to the original");
	assert(fp.lifecycle.copyInto(copy, original), "deep copy succeeded");
	assert(copy.related.ptr !is original.related.ptr, "a copy owns its own dynarray");
	assert(copy.related[0] == 1, "a copy holds the original's entities");

	copy.finalize();
	assert(copy.related.isNull, "finalize releases the dynarray");
	copy.finalize();
	// A refused copy says so and leaves the destination empty.
	auto previous = fp.testing.limitAllocations(0);
	immutable refused = fp.lifecycle.copyInto(copy, original);
	fp.testing.restoreAllocator(previous);
	assert(!refused, "copyInto reports the refused allocation");
	assert(copy.related.isNull, "a refused copy leaves the destination empty");
	original.finalize();

	// Encoding round-trips terms too, and an empty relation stays without a dynarray.
	alias Terms = Relation!(dynamicArity, Holds.terms);
	static assert(ecrs.registry.hasSerialize!Terms, "a dynamic term relation has a serialize hook");
	static assert(!ecrs.registry.hasSerialize!(Relation!3), "a fixed relation has no serialize hook");
	Terms terms, decoded, blank, decodedBlank;
	assert(fp.dynarray.pushBack(terms.related, Term()), "variable term appended");
	assert(fp.dynarray.pushBack(terms.related, Term(ecrs.registry.EntityId(4))), "entity term appended");
	scope(exit) terms.finalize();
	scope(exit) decoded.finalize();
	fp.dynarray.DynamicArray!ubyte bytes;
	scope(exit) fp.dynarray.free(bytes);
	assert(Terms.serialize(terms, bytes), "term relation serialized");
	assert(Terms.serialize(blank, bytes), "empty term relation serialized");
	const(ubyte)[] data = bytes.slice;
	assert(Terms.deserialize(decoded, data), "term relation deserialized");
	assert(Terms.deserialize(decodedBlank, data), "empty term relation deserialized");
	assert(data.length == 0, "deserialize consumed every byte");
	assert(decoded.related.size == 2, "the decoded relation keeps its length");
	assert(decoded.related[0].isVariable, "a variable term stays a variable");
	assert(decoded.related[1].constant == 4, "an entity term keeps its entity");
	assert(decodedBlank.related.isNull, "an empty relation decodes without a dynarray");
	data = bytes.slice[0 .. ulong.sizeof + Term.sizeof];
	assert(!Terms.deserialize(decodedBlank, data), "truncated term data is refused");
	assert(decodedBlank.related.isNull, "a refused decode leaves the relation empty");

	// A container of relations frees each one's dynarray with itself.
	fp.dynarray.DynamicArray!Dynamic list;
	Dynamic element;
	assert(element.related.pushBack(ecrs.registry.EntityId(2)), "entity appended to the element");
	assert(list.pushBack(element), "relation appended to the list"); // hands the dynarray over, so `element` must not end it
	assert(list[0].related[0] == 2, "the list holds the handed-over relation");
	fp.dynarray.free(list);

	// A struct mixing in `Relates` beside its own fields is whole to every hook: two relating alike but differing elsewhere are different values.
	static struct Weighted { mixin Relates!"to"; int weight; }
	assert(!fp.lifecycle.equal(Weighted([1], 2), Weighted([1], 3)), "relations differing beside their slots are unequal");
	assert(fp.lifecycle.equal(Weighted([1], 2), Weighted([1], 2)), "relations alike in every field are equal");
	assert(fp.lifecycle.contentHash(Weighted([1], 2)) != fp.lifecycle.contentHash(Weighted([1], 3)), "distinct values produce distinct hashes");
	static import fp.string;
	static struct Labelled { mixin Relates; fp.lifecycle.Owned!char label; Relation!1 also; int weight; }
	Labelled labelled, copied;
	assert(fp.dynarray.pushBack(labelled.related, ecrs.registry.EntityId(1)), "entity appended to the labelled relation");
	labelled.label = fp.lifecycle.Owned!char(fp.string.clone("x").get.ptr);
	labelled.also.related[0] = 2;
	labelled.weight = 7;
	assert(fp.lifecycle.copyInto(copied, labelled), "deep copy succeeded");
	assert(copied.label.pointer !is labelled.label.pointer, "a copy owns its own label");
	assert(copied.label.pointer[0] == 'x', "a copy holds the label's text");
	assert(copied.weight == 7, "a copy holds the plain field");
	assert(fp.lifecycle.equal(copied, labelled), "a copy equals its original");
	copied.finalize();
	assert(copied.label.pointer is null, "finalize ends the owned field");
	assert(copied.related.isNull, "finalize releases the dynarray");
	// A refused field ends the fields copied before it and the copy's own dynarray, whichever allocation was refused.
	static struct TwoLabels { mixin Relates; fp.lifecycle.Owned!char first; fp.lifecycle.Owned!char second; }
	TwoLabels two, twoCopy;
	assert(fp.dynarray.pushBack(two.related, ecrs.registry.EntityId(1)), "entity appended to the two-label relation");
	two.first = fp.lifecycle.Owned!char(fp.string.clone("a").get.ptr);
	two.second = fp.lifecycle.Owned!char(fp.string.clone("b").get.ptr);
	foreach (allowed; 0 .. 3) {
		previous = fp.testing.limitAllocations(allowed);
		immutable copiedTwo = fp.lifecycle.copyInto(twoCopy, two);
		fp.testing.restoreAllocator(previous);
		assert(!copiedTwo, "copyInto reports the refused allocation");
		assert(twoCopy.related.isNull, "a refused copy releases its dynarray");
		assert(twoCopy.first.pointer is null, "a refused copy ends the field copied before");
		assert(twoCopy.second.pointer is null, "a refused copy leaves the refused field empty");
	}
	assert(fp.lifecycle.copyInto(twoCopy, two), "copy within budget succeeded");
	assert(fp.lifecycle.equal(twoCopy, two), "the copy equals its original");
	twoCopy.finalize();
	two.finalize();
	// A renumbering reaches ids in the other fields, once each, however it is reached.
	immutable ecrs.registry.EntityId[3] swap = [0, 2, 1];
	Labelled.remapEntities(labelled, swap[]);
	assert(labelled.related[0] == 2, "remapEntities relabels the slots");
	assert(labelled.also.related[0] == 1, "remapEntities relabels a relation field");
	remapHeldIds(labelled, swap[]);
	assert(labelled.related[0] == 1, "remapHeldIds relabels the slots");
	assert(labelled.also.related[0] == 2, "remapHeldIds relabels a relation field");
	// Encoding carries the other fields of bytes; an owned field needs hooks of its own.
	static struct Counted { mixin Relates; int weight; }
	static assert(!__traits(compiles, { fp.dynarray.DynamicArray!ubyte encoded; Labelled probe; Labelled.serialize(probe, encoded); }), "relation with unserializable extra field does not expose serialize");
	Counted counted, decodedCount;
	assert(counted.related.pushBack(ecrs.registry.EntityId(3)), "entity appended to the counted relation");
	counted.weight = 5;
	scope(exit) counted.finalize();
	scope(exit) decodedCount.finalize();
	fp.dynarray.DynamicArray!ubyte encoded;
	scope(exit) fp.dynarray.free(encoded);
	assert(Counted.serialize(counted, encoded), "serialization succeeded");
	const(ubyte)[] encoding = encoded.slice;
	assert(Counted.deserialize(decodedCount, encoding), "relation with a plain field deserialized");
	assert(encoding.length == 0, "deserialize consumed every byte");
	assert(fp.lifecycle.equal(decodedCount, counted), "the plain field round-trips");
	encoding = encoded.slice[0 .. $ - 1];
	Counted truncated;
	assert(!Counted.deserialize(truncated, encoding), "truncated data is refused");
	assert(truncated.related.isNull, "a refused decode leaves the relation empty");
	assert(encoding.length == encoded.size - 1, "a refused decode consumes nothing");
	labelled.finalize();
}

@system unittest {
	// A struct mixing in `Relates` is a relation of its own type: same shape and hooks, a distinct component.
	static struct Members { mixin Relates; }
	static struct Owners { mixin Relates; }
	static assert(ecrs.registry.shapeFor!Members == ecrs.registry.RelationShape(1, true), "dynamic Relates struct reports dynamic 1-column shape");
	static assert(ecrs.registry.hasRemapEntities!Members, "a dynamic Relates struct has a remapEntities hook");
	static assert(ecrs.registry.hasSerialize!Members, "a dynamic Relates struct has a serialize hook");
	static assert(!fp.lifecycle.isBitMoveable!Members, "dynamic Relates struct is not bit-moveable");
	static assert(ecrs.registry.componentName!Members != ecrs.registry.componentName!Owners, "distinct Relates structs have distinct component names");

	// Content hash and equality read the slots, not the dynarray pointer.
	Members first, second, empty;
	scope(exit) first.finalize();
	scope(exit) second.finalize();
	assert(fp.dynarray.pushBack(first.related, ecrs.registry.EntityId(1)), "first entity appended");
	assert(fp.dynarray.pushBack(first.related, ecrs.registry.EntityId(2)), "second entity appended");
	assert(fp.lifecycle.copyInto(second, first), "deep copy succeeded");
	assert(first.related.ptr !is second.related.ptr, "a copy owns its own dynarray");
	assert(Members.equal(first, second), "a copy equals its original");
	assert(Members.contentHash(first) == Members.contentHash(second), "a copy hashes as its original");
	assert(!Members.equal(first, empty), "a filled relation differs from an empty one");
	second.related[1] = 3;
	assert(!Members.equal(first, second), "changing a slot makes the relations unequal");
	assert(Members.contentHash(first) != Members.contentHash(second), "changing a slot changes the hash");

	// Terms compare by the half of the union in use: a variable never equals an entity of the same number.
	alias Terms = Relation!(1, Holds.terms);
	Terms variable, constant, sameVariable;
	variable.related[0] = Term();
	variable.related[0].variableId = 5;
	constant.related[0] = Term(ecrs.registry.EntityId(5));
	sameVariable.related[0] = Term();
	sameVariable.related[0].variableId = 5;
	assert(!Terms.equal(variable, constant), "a variable never equals an entity of the same number");
	assert(Terms.contentHash(variable) != Terms.contentHash(constant), "a variable hashes apart from an entity of the same number");
	assert(Terms.equal(variable, sameVariable), "the same variable is equal");
	assert(Terms.contentHash(variable) == Terms.contentHash(sameVariable), "the same variable hashes alike");

	// Named slots read and write `related`, so the hooks and the relation shape still see them, and positional literals still reach later fields.
	static struct Edge { mixin Relates!("from", "to"); }
	static struct Typed { mixin Relates!(1, Holds.terms, "subject"); }
	static assert(Edge.sizeof == 2 * ecrs.registry.EntityId.sizeof, "named slots add no storage");
	static assert(ecrs.registry.shapeFor!Edge == ecrs.registry.RelationShape(2, false), "a named binary relation has a fixed two-slot shape");
	static assert(!__traits(compiles, { static struct Partial { mixin Relates!(2, Holds.entities, "only"); } }), "Relates rejects partial slot name list");
	Edge edge;
	assert(edge.from == ecrs.registry.invalidEntity, "named slots start as invalidEntity");
	edge.from = 1;
	edge.to = 2;
	immutable ecrs.registry.EntityId[3] swap = [0, 2, 1];
	Edge.remapEntities(edge, swap[]);
	assert(edge.from == 2, "remapping relabels the first named slot");
	assert(edge.to == 1, "remapping relabels the second named slot");
	assert(edge.related == [2, 1], "named slots read and write related");
	static struct Tagged { mixin Relates!"owner"; int tag; }
	const tagged = Tagged([7], 8);
	assert(tagged.owner == 7, "a positional literal fills the named slot");
	assert(tagged.tag == 8, "a positional literal reaches the later field");
	assert(Tagged.sizeof == ecrs.registry.EntityId.sizeof + int.sizeof, "named slots add no storage");
	Typed typed;
	typed.subject = Term(ecrs.registry.EntityId(1));
	Typed.remapEntities(typed, swap[]);
	assert(typed.related[0].constant == 2, "remapping relabels a named term slot");
}

@system unittest {
	// A RelatesEach list remaps, hashes, compares, copies and frees its elements, ids nested in fields included.
	static import fp.testing;
	static struct Owner { mixin Relates!"owner"; }
	static struct Entry { Owner by; Relation!dynamicArity targets; uint position; }
	static struct Log { mixin RelatesEach!(Entry, "entries"); }
	static assert(ecrs.registry.hasRemapEntities!Log, "a RelatesEach component has a remapEntities hook");
	static assert(!fp.lifecycle.isBitMoveable!Log, "a RelatesEach component is not bit-moveable");

	Log log, copy;
	scope(exit) log.finalize();
	scope(exit) copy.finalize();
	Entry entry;
	entry.by.owner = 1;
	entry.position = 5;
	assert(fp.dynarray.pushBack(entry.targets.related, ecrs.registry.EntityId(2)), "target appended to the entry");
	assert(fp.dynarray.pushBack(log.entries, entry), "entry appended to the log");

	assert(log.copyTo(copy), "deep copy succeeded");
	assert(copy.entries.ptr !is log.entries.ptr, "a copied list owns its own dynarray");
	assert(copy.entries[0].targets.related.ptr !is log.entries[0].targets.related.ptr, "a copied element owns its own dynarray");
	assert(Log.equal(log, copy), "a copied list equals its original");
	assert(Log.contentHash(log) == Log.contentHash(copy), "a copied list hashes as its original");

	immutable ecrs.registry.EntityId[3] remap = [0, 2, 1];
	Log.remapEntities(log, remap[]);
	assert(log.entries[0].by.owner == 2, "remapping relabels a nested relation");
	assert(log.entries[0].targets.related[0] == 1, "remapping relabels an element's relation");
	assert(log.entries[0].position == 5, "remapping leaves plain fields");
	assert(!Log.equal(log, copy), "a remapped list differs from its earlier copy");

	// A refused copy of the list, of an element or of a field beside the list says so and leaves the destination empty.
	static import fp.string;
	static struct Noted { mixin RelatesEach!(Entry, "entries"); fp.lifecycle.Owned!char note; }
	Noted noted, notedCopy;
	scope(exit) noted.finalize();
	Entry other;
	assert(fp.dynarray.pushBack(other.targets.related, ecrs.registry.EntityId(1)), "target appended to the other entry");
	assert(fp.dynarray.pushBack(noted.entries, other), "entry appended to the noted log");
	noted.note = fp.lifecycle.Owned!char(fp.string.clone("n").get.ptr);
	foreach (allowed; 0 .. 3) {
		auto previous = fp.testing.limitAllocations(allowed);
		immutable copiedNoted = noted.copyTo(notedCopy);
		fp.testing.restoreAllocator(previous);
		assert(!copiedNoted, "copyTo reports the refused allocation");
		assert(notedCopy.entries.isNull, "a refused copy leaves no list");
		assert(notedCopy.note.pointer is null, "a refused copy leaves no note");
	}
	assert(noted.copyTo(notedCopy), "copy within budget succeeded");
	assert(Noted.equal(noted, notedCopy), "the copy equals its original");
	notedCopy.finalize();

	// RelatesEach exposes visitEntities and serializes when its element type is encodable.
	static struct SimpleLog { mixin RelatesEach!(Relation!1, "entries"); }
	static assert(ecrs.registry.hasVisitEntities!SimpleLog, "a RelatesEach component has a visitEntities hook");
	static assert(ecrs.registry.hasSerialize!SimpleLog, "a bit-moveable RelatesEach component has serialize hooks");
	SimpleLog simple, restored;
	scope(exit) simple.finalize();
	scope(exit) restored.finalize();
	assert(fp.dynarray.pushBack(simple.entries, Relation!1([3])), "first relation appended");
	assert(fp.dynarray.pushBack(simple.entries, Relation!1([7])), "second relation appended");
	ecrs.registry.EntityId[2] visitedIds;
	size_t visitedCount = 0;
	static struct Sink { ecrs.registry.EntityId* ids; size_t* count; }
	static void collect(ecrs.registry.EntityId id, void* data) @nogc nothrow {
		auto sink = cast(Sink*) data;
		sink.ids[(*sink.count)++] = id;
	}
	auto sink = Sink(visitedIds.ptr, &visitedCount);
	SimpleLog.visitEntities(simple, &collect, &sink);
	assert(visitedCount == 2, "visitEntities saw both entries");
	assert(visitedIds[0] == 3, "first visited id matches");
	assert(visitedIds[1] == 7, "second visited id matches");
	fp.dynarray.DynamicArray!ubyte encoded;
	scope(exit) fp.dynarray.free(encoded);
	assert(SimpleLog.serialize(simple, encoded), "SimpleLog serialized");
	const(ubyte)[] raw = fp.dynarray.slice(encoded);
	assert(SimpleLog.deserialize(restored, raw), "SimpleLog deserialized");
	assert(raw.length == 0, "SimpleLog consumed all bytes");
	assert(SimpleLog.equal(simple, restored), "SimpleLog round-tripped identically");
}
