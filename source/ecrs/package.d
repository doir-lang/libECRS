/// Top-level convenience module that re-exports every `ecrs` submodule.
/// Use `import ecrs;` to pull everything in at once, or `static import ecrs.context;` and similar to keep names qualified.
module ecrs;

public import ecrs.context;
public import ecrs.datalog;
public import ecrs.hooks;
public import ecrs.query;
public import ecrs.registry;
public import ecrs.relation;
public import ecrs.schedules;
public import ecrs.serialization;
public import ecrs.storage;
public import ecrs.tree;
