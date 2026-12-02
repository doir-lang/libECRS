/// The entity and component database, `Context`: entity/component storage, transactions, concurrent writes, renumbering, and sorting.
///
/// There is deliberately no `Entity` handle wrapping a thread-local current context: callers pass the `Context`, and an `EntityId` where relevant, to every function.
module ecrs.context;

public import ecrs.context.remap;
public import ecrs.context.store;
public import ecrs.context.transaction;
