/// Read-only `fp.tree` views over entity hierarchies stored in a `Context`.
/// Each entity's children come from a dynamic `Relates` component, and its optional parent comes from a single-slot `Relates!1` component.
/// Use these views with `fp.tree` algorithms (`count`, `nodes`, `depthOf`, `isAncestor`, `validateInvariants`) while mutating the underlying components directly.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.relation;
/// static import fp.dynarray;
/// static import fp.tree;
/// static struct Kids { mixin ecrs.relation.Relates; }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable root = ecrs.context.addEntity(store), leaf = ecrs.context.addEntity(store);
/// assert(fp.dynarray.pushBack(ecrs.context.addComponent!Kids(store, root).related, leaf));
/// assert(fp.tree.count(View!(Kids, 8)(&store), root).get == 2);
/// ---
module ecrs.tree;

static import ecrs.context;
import ecrs.context : findComponent;
static import ecrs.registry;
static import fp.dynarray;
import fp.dynarray : slice;
version(unittest) {
	static import ecrs.relation;
	static import fp.algorithms;
	static import fp.tree;
}

/// Read-only tree view over entities in `store` compatible with `fp.tree` algorithms.
/// Reads each entity's children from its `Children` component (up to maximum traversal depth `depth`), and optionally its parent from `Parent` (`noParent` if absent).
///
/// Params:
///   Children = Relation component type listing each entity's children.
///   depth = Nesting depth.
///   Parent = Optional single-slot relation component naming each entity's parent, or `void`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.relation;
/// static struct Up { mixin ecrs.relation.Relates!"parent"; }
/// static struct Down { mixin ecrs.relation.Relates; }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// auto view = View!(Down, 4, Up)(&store);
/// assert(view.children(entity).length == 0);
/// assert(view.parent(entity) == view.noParent);
/// ---
struct View(Children, size_t depth, Parent = void) {
	static assert(Children.isDynamic, "children listed in a fixed relation");
	static assert(is(Parent == void) || Parent.init.related.length == 1, "parent component must have one slot");

	const(ecrs.context.Context)* store; /// The store the entities are in.

	alias Index = ecrs.registry.EntityId; /// A node is an entity.
	enum size_t maxDepth = depth; /// The deepest a walk goes.

	/// Entity `entity`'s children, in order.
	///
	/// Params:
	///   entity = Entity identifier.
	///
	/// Returns: Slice of child entity ids of `entity`, or empty if `entity` has no `Children` component.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import ecrs.relation;
	/// static struct Lists { mixin ecrs.relation.Relates; }
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// assert(View!(Lists, 4)(&store).children(ecrs.context.addEntity(store)).length == 0);
	/// ---
	const(Index)[] children(Index entity) const {
		assert(store !is null, "view of no store");

		const list = (*store).findComponent!Children(entity);
		return list is null ? null : list.related.slice;
	}

	static if (!is(Parent == void)) {
		enum Index noParent = ecrs.registry.invalidEntity; /// What `parent` gives for an entity with no parent.

		/// Entity `entity`'s parent, or `noParent`.
		///
		/// Params:
		///   entity = Entity whose parent to read.
		///
		/// Returns: The parent entity, or `noParent` if `entity` has none.
		///
		/// Examples:
		/// ---
		/// static import ecrs.context;
		/// static import ecrs.relation;
		/// static struct Owner { mixin ecrs.relation.Relates!"parent"; }
		/// static struct Owned { mixin ecrs.relation.Relates; }
		/// auto store = ecrs.context.create();
		/// scope(exit) ecrs.context.free(store);
		/// immutable parent = ecrs.context.addEntity(store), child = ecrs.context.addEntity(store);
		/// assert(ecrs.context.setComponent!Owner(store, child, Owner([parent])));
		/// assert(View!(Owned, 4, Owner)(&store).parent(child) == parent);
		/// ---
		Index parent(Index entity) const {
			assert(store !is null, "view of no store");

			const up = (*store).findComponent!Parent(entity);
			return up is null ? noParent : up.related[0];
		}
	}
}


version(unittest) {
	private struct TreeTestChildren { mixin ecrs.relation.Relates; }
	private struct TreeTestParent { mixin ecrs.relation.Relates!"parent"; }
}

@nogc nothrow:

@system unittest {
	// Random trees built as a parent table, then as entities, walked through the view and checked against the table.
	enum size_t deepest = 6;
	alias Tree = View!(TreeTestChildren, deepest, TreeTestParent);
	foreach (seed; 0 .. 100) {
		auto random = fp.algorithms.createRandom(seed);
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		immutable size = 1 + fp.algorithms.randomBelow(random, 40);
		ecrs.registry.EntityId[40] entities;
		size_t[40] depths;
		auto view = Tree(&store);
		foreach (i; 0 .. size) {
			entities[i] = ecrs.context.addEntity(store);
			assert(entities[i] != ecrs.registry.invalidEntity, "addEntity gave a live id");
			if (i == 0) continue;
			size_t parent = fp.algorithms.randomBelow(random, i);
			while (depths[parent] >= deepest) --parent;
			depths[i] = depths[parent] + 1;
			assert(ecrs.context.setComponent!TreeTestParent(store, entities[i], TreeTestParent([entities[parent]])), "component value was set");
			auto list = ecrs.context.ensureComponent!TreeTestChildren(store, entities[parent]);
			assert(list !is null, "parent's children component exists");
			assert(fp.dynarray.pushBack(list.related, entities[i]), "child appended to its parent's list");
		}
		assert(fp.tree.validateInvariants(view, entities[0]), "entity tree view satisfies the tree invariants");
		assert(fp.tree.count(view, entities[0]).get == size, "tree counts every entity");
		foreach (i; 0 .. size) {
			assert(fp.tree.depthOf(view, entities[i]) == depths[i], "node depth matches the depth it was built at");
			assert(i == 0 || fp.tree.isAncestor(view, entities[0], entities[i]), "root is an ancestor of every node");
		}
		size_t visited = 0;
		foreach (entity; fp.tree.nodes!(fp.tree.Order.postorder)(view, entities[0])) {
			if (entity == entities[0]) assert(visited == size - 1, "postorder reaches the root after every other node");
			++visited;
		}
		assert(visited == size, "postorder visits every node once");

		if (size > 1) {
			immutable moved = entities[1 + fp.algorithms.randomBelow(random, size - 1)];
			ecrs.context.getForWriting!TreeTestParent(store, moved).related[0] = moved;
			assert(!fp.tree.validateInvariants(view, entities[0]), "cyclic tree rejected by validator");
		}
	}
}
