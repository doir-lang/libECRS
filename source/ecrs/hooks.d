/// Component hook types, relation shapes, and compile-time hook introspection.
///
/// `EntityId` lives here so every lower module (`ecrs.registry`, `ecrs.storage`, `ecrs.relation`) can share it without import cycles.
module ecrs.hooks;

static import fp.dynarray;
static import fp.lifecycle;
static import std.traits;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// An entity's unique identifier (its index in a `Context`'s entity table).
alias EntityId = uint;

/// Sentinel id that never refers to a live entity.
/// Every `Context` reserves slot 0 for `invalidEntity`, and compacting a context replaces references to freed entities with it.
enum EntityId invalidEntity = 0;


/// Callback that updates every entity id stored inside a type-erased component, replacing each `oldId` with `remap[oldId]`.
alias RemapFunction = void function(void* element, const(EntityId)[] remap) @nogc nothrow;

/// Callback invoked for each entity id held inside a component during graph traversal.
alias EntityVisitor = void function(EntityId entity, void* userData) @nogc nothrow;

/// Callback that calls `visitor(entity, userData)` for every entity id stored inside a type-erased component.
alias VisitFunction = void function(const(void)* element, EntityVisitor visitor, void* userData) @nogc nothrow;

/// Callback that appends a type-erased component's serialized bytes to `out_`.
/// Returns `false` if allocation fails.
alias SerializeFunction = bool function(const(void)* element, ref fp.dynarray.DynamicArray!ubyte out_) @nogc nothrow;

/// Callback that decodes a component from the front of `data` into the zero-initialized `element`, advancing `data` past the consumed bytes.
/// Returns `false` if `data` is malformed or allocation fails, leaving `element` in a valid state for finalization.
alias DeserializeFunction = bool function(void* element, ref const(ubyte)[] data) @nogc nothrow;


/// Describes how `ecrs.datalog` interprets a component as a relation: the owning entity followed by `columns` entity ids starting at offset 0 of the component.
/// A fixed relation stores one tuple of `columns` ids, a dynamic relation stores a growable array of `columns`-wide tuples, and `columns == 0` represents a unary tag (present or absent).
///
/// Examples:
/// ---
/// RelationShape binary = RelationShape(1, false, RelationTrait.transitive);
/// assert(binary.columns == 1);
/// assert(!binary.dynamic);
/// assert(binary.traits == RelationTrait.transitive);
/// ---
struct RelationShape {
	ushort columns = 0; /// Number of target entity columns after the owning entity.
	bool dynamic = false; /// Whether the related ids are stored in a dynamic array rather than a fixed-size array.
	ubyte traits = 0; /// Bitmask of `RelationTrait` flags, configured via `ecrs.registry.setRelationTraits`.
}

/// Flags that change how Datalog queries interpret a binary relation (`columns == 1`) without altering the stored facts.
/// `transitive` follows chains of edges, `symmetric` treats every edge as bidirectional, and `reflexive` relates every entity in the relation to itself.
///
/// Examples:
/// ---
/// immutable uint flags = RelationTrait.transitive | RelationTrait.symmetric;
/// assert((flags & RelationTrait.transitive) != 0);
/// assert((flags & RelationTrait.reflexive) == 0);
/// ---
enum RelationTrait : uint {
	transitive = 1 << 0, /// Follow multi-step paths (transitive closure).
	symmetric = 1 << 1, /// Treat every edge `(a, b)` as also implying `(b, a)`.
	reflexive = 1 << 2, /// Treat every entity in the relation as related to itself.
}

/// Lifecycle, entity-remapping, and serialization callbacks registered for a component type.
/// Storing these in the registry lets type-erased storage finalize components and remap entity ids during `ecrs.context.reorderEntities` using only a runtime `ComponentId`.
/// A `null` callback means the component type does not need that operation.
///
/// Examples:
/// ---
/// Hooks empty;
/// assert(empty.finalizer is null);
/// assert(empty.remapFunction is null);
/// assert(!empty.opaque);
/// ---
struct Hooks {
	fp.lifecycle.Finalizer finalizer = null; /// Cleans up a component before its slot is destroyed or overwritten.
	RemapFunction remapFunction = null; /// Updates entity ids inside the component whenever entities are renumbered.
	VisitFunction visitFunction = null; /// Reports every entity id inside the component during subgraph traversal.
	SerializeFunction serializeFunction = null; /// Custom serializer used by `ecrs.serialization` instead of raw byte copying.
	DeserializeFunction deserializeFunction = null; /// Custom deserializer matching `serializeFunction`.
	RelationShape shape; /// How `ecrs.datalog` reads this component as a relation.
	bool opaque = false; /// True if the component contains pointers, so raw byte serialization is unsafe without custom hooks.
}


// --- type introspection ------------------------------------------------------

/// Evaluates to `true` if `T` defines `static void remapEntities(ref T, const(EntityId)[] remap)` to update entity ids when entities are renumbered.
///
/// Examples:
/// ---
/// static struct Link { EntityId target; static void remapEntities(ref Link self, const(EntityId)[] remap) @nogc nothrow { self.target = remap[self.target]; } }
/// static assert(hasRemapEntities!Link);
/// static assert(!hasRemapEntities!int);
/// ---
enum hasRemapEntities(T) = __traits(compiles, {
	T value = T.init;
	const(EntityId)[] remap;
	T.remapEntities(value, remap);
});

/// Evaluates to `true` if `T` defines `static void visitEntities(ref const T, EntityVisitor, void*)` to enumerate every entity id stored inside it.
///
/// Examples:
/// ---
/// static struct Link {
/// 	EntityId target;
/// 	static void visitEntities(ref const Link self, EntityVisitor visitor, void* userData) @nogc nothrow { visitor(self.target, userData); }
/// }
/// static assert(hasVisitEntities!Link);
/// static assert(!hasVisitEntities!int);
/// ---
enum hasVisitEntities(T) = __traits(compiles, {
	const T value = T.init;
	EntityVisitor visitor;
	void* userData;
	T.visitEntities(value, visitor, userData);
});

/// Evaluates to `true` if `T` defines both `static bool serialize(const ref T, ref fp.dynarray.DynamicArray!ubyte)` and `static bool deserialize(ref T, ref const(ubyte)[])` for `ecrs.serialization`.
///
/// Examples:
/// ---
/// static struct Boxed {
/// 	int* value;
/// 	static bool serialize(const ref Boxed, ref fp.dynarray.DynamicArray!ubyte) @nogc nothrow { return true; }
/// 	static bool deserialize(ref Boxed, ref const(ubyte)[]) @nogc nothrow { return true; }
/// }
/// static assert(hasSerialize!Boxed);
/// static assert(!hasSerialize!int);
/// ---
enum hasSerialize(T) = __traits(compiles, {
	const T source = T.init;
	T destination = T.init;
	fp.dynarray.DynamicArray!ubyte out_;
	const(ubyte)[] data;
	bool written = T.serialize(source, out_);
	bool read = T.deserialize(destination, data);
});

/// Infers the `RelationShape` of `T` if it mixes in `ecrs.relation.Relates` with entity slots (not term slots).
/// Non-relation types default to `RelationShape.init` (a unary tag predicate).
///
/// Params:
///   T = Component type to inspect.
///
/// Examples:
/// ---
/// static struct Pair { enum bool isDynamic = false, holdsTerms = false; EntityId[2] related; }
/// static assert(shapeFor!Pair == RelationShape(2, false));
/// static assert(shapeFor!int == RelationShape.init);
/// ---
template shapeFor(T) {
	static if (__traits(compiles, T.isDynamic) && __traits(compiles, T.holdsTerms) && !T.holdsTerms) {
		static assert(T.related.offsetof == 0, "Relates mixin must be the first field of its struct");
		static if (T.isDynamic) enum shapeFor = RelationShape(1, true);
		else enum shapeFor = RelationShape(typeof(T.init.related).length, false);
	} else
		enum shapeFor = RelationShape.init;
}

/// Builds a `Hooks` descriptor for component type `T` by inspecting its finalizer, `remapEntities`, `shapeFor!T`, pointer indirections, and custom serialization methods.
///
/// Params:
///   T = Component type to derive lifecycle, remap, and serialization hooks for.
///
/// Returns: `Hooks` descriptor populated for `T`.
///
/// Examples:
/// ---
/// static struct Owner { int* data; void finalize() @nogc nothrow { data = null; } }
/// assert(hooksFor!Owner().finalizer !is null);
/// assert(hooksFor!Owner().opaque);
/// assert(hooksFor!int() == Hooks.init);
/// ---
Hooks hooksFor(T)() {
	Hooks hooks;
	hooks.finalizer = fp.lifecycle.finalizerOf!T();
	static if (hasRemapEntities!T) hooks.remapFunction = &remapThunk!T;
	static if (hasVisitEntities!T) hooks.visitFunction = &visitThunk!T;
	hooks.shape = shapeFor!T;
	hooks.opaque = std.traits.hasIndirections!T;
	static if (hasSerialize!T) {
		hooks.serializeFunction = &serializeThunk!T;
		hooks.deserializeFunction = &deserializeThunk!T;
	}

	assert((hooks.serializeFunction is null) == (hooks.deserializeFunction is null), "component that encodes must also decode");
	return hooks;
}


// --- helpers -----------------------------------------------------------------

// wrapper: adapts a call to the function-pointer type a hook slot requires
private void remapThunk(T)(void* component, const(EntityId)[] remap) @trusted { T.remapEntities(*cast(T*) component, remap); }

// wrapper: adapts a call to the function-pointer type a hook slot requires
private void visitThunk(T)(const(void)* component, EntityVisitor visitor, void* userData) @trusted { T.visitEntities(*cast(const(T)*) component, visitor, userData); }

// wrapper: adapts a call to the function-pointer type a hook slot requires
private bool serializeThunk(T)(const(void)* component, ref fp.dynarray.DynamicArray!ubyte out_) @trusted { return T.serialize(*cast(const(T)*) component, out_); }

// wrapper: adapts a call to the function-pointer type a hook slot requires
private bool deserializeThunk(T)(void* component, ref const(ubyte)[] data) @trusted { return T.deserialize(*cast(T*) component, data); }


@system unittest {
	// hooksFor collects finalizer, remap, shape, opacity, and serialization thunks.
	static struct Owns {
		int* pointer;
		void finalize() @nogc nothrow { pointer = null; }
	}
	static struct Refers {
		EntityId target;
		static void remapEntities(ref Refers self, const(EntityId)[] remap) @nogc nothrow {
			if (self.target < remap.length) self.target = remap[self.target];
		}
		static void visitEntities(ref const Refers self, EntityVisitor visitor, void* userData) @nogc nothrow {
			visitor(self.target, userData);
		}
	}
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
	static struct Plain { int value; }

	immutable owns = hooksFor!Owns();
	assert(owns.finalizer !is null, "a type with finalize gets a finalizer");
	assert(owns.remapFunction is null, "a type without remapEntities gets no remap hook");
	assert(owns.opaque, "a type holding a pointer is opaque");
	Owns held = Owns(cast(int*) 1);
	owns.finalizer(cast(inout(ubyte)[]) (cast(ubyte*) &held)[0 .. Owns.sizeof]);
	assert(held.pointer is null, "the finalizer thunk ran the type's finalize");

	immutable refers = hooksFor!Refers();
	assert(refers.finalizer is null, "a type without finalize gets no finalizer");
	assert(refers.remapFunction !is null, "a type with remapEntities gets a remap hook");
	assert(refers.visitFunction !is null, "a type with visitEntities gets a visit hook");
	Refers referring = Refers(1);
	EntityId visited = invalidEntity;
	static void recordEntity(EntityId entity, void* userData) @nogc nothrow { *cast(EntityId*) userData = entity; }
	refers.visitFunction(&referring, &recordEntity, &visited);
	assert(visited == 1, "the visit thunk reported the held entity");
	immutable EntityId[2] remap = [0, 5];
	refers.remapFunction(&referring, remap[]);
	assert(referring.target == 5, "the remap thunk relabelled the held entity");

	immutable encoded = hooksFor!Encoded();
	assert(encoded.serializeFunction !is null, "a serializable type gets a serialize hook");
	assert(encoded.deserializeFunction !is null, "a serializable type gets a deserialize hook");
	fp.dynarray.DynamicArray!ubyte bytes;
	scope(exit) fp.dynarray.free(bytes);
	Encoded source = Encoded(9), decoded;
	assert(encoded.serializeFunction(&source, bytes), "serialization succeeded");
	const(ubyte)[] data = fp.dynarray.slice(bytes);
	assert(encoded.deserializeFunction(&decoded, data), "the deserialize thunk accepts what serialize wrote");
	assert(data.length == 0, "deserialize consumed every byte");
	assert(decoded.value == 9, "the value round-trips");

	assert(hooksFor!Plain() == Hooks.init, "plain data gets no hooks");
}
