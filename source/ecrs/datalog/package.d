/// A Datalog query engine built directly on top of the entity-component store.
/// Every component is treated as a relation `C(owner, columns...)` according to its `ecrs.registry.RelationShape`, so base facts and derived facts all live in the same store.
///
/// A `Program` holds a set of rules that derive new relations from existing components.
/// Declare each output relation with `derived`, add rules with `addRule`, and run the program with `evaluate` or `query`.
/// Only the program should write to relations it declared with `derived`; base relations are ordinary components maintained by your own code.
///
/// `evaluate` runs rules bottom-up in stratified order and writes the derived facts back into the store.
/// It tracks component generations so a group of rules only reruns when one of its inputs has changed.
/// If you pass a thread pool, joins and large fact insertions run in parallel.
/// Use `evaluation` to wrap a program as an `ecrs.schedules` schedule that runs between systems writing base facts and systems reading derived ones.
///
/// An `invalidEntity` value in a relation slot means no target, so tuples containing it are ignored.
/// Binary relations can also carry `ecrs.registry.RelationTrait` flags (such as `symmetric` or `transitive`), which are applied automatically during joins.
module ecrs.datalog;

public import ecrs.datalog.program;
public import ecrs.datalog.solver;
