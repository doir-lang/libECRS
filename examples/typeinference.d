/// Type inference in Datalog over a tiny expression language, whose syntax tree is entities and relation components.
/// Rules propagate types from literals and annotations through bindings, additions and calls, then flag ill-typed expressions by negation.
///
/// The program it checks:
/// ---
/// let one = 1
/// let two = 2
/// let isZero: Int -> Bool
/// let sum = one + two
/// let test = isZero(sum)
/// let bad = isZero(test)
/// let oops = test + one
/// ---
module examples.typeinference;

static import ecrs.context;
import ecrs.context : addComponent, addEntity, getComponent;
static import ecrs.datalog;
import ecrs.datalog : addRule, derived, negate, query, withArguments;
static import ecrs.registry;
static import ecrs.relation;
import ecrs.relation : asTerm;
static import fp.dynarray;
import fp.dynarray : pushBack;
static import fp.io;

private struct Name { const(char)* text; }
private struct IntLiteral {}
private struct AddExpr {}

// The same component type, kept apart as distinct relations by its `unique` parameter.
private alias Link = ecrs.relation.Relation!1;
private enum : size_t { initUnique = 1, calleeUnique, argumentUnique, annotationUnique, paramUnique, returnsUnique }
private alias Operands = ecrs.relation.Relation!(ecrs.relation.dynamicArity);

extern(C) int main() {
	scope(exit) ecrs.registry.free();
	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);

	// Each step can fail only by running out of memory, which a real program would handle more gracefully.
	bool failed = false;
	ecrs.registry.EntityId node(const(char)* name) {
		immutable entity = context.addEntity();
		auto component = entity == ecrs.registry.invalidEntity ? null : context.addComponent!Name(entity);
		if (component is null) {
			failed = true;
			return ecrs.registry.invalidEntity;
		}
		component.text = name;
		return entity;
	}
	void link(size_t unique)(ecrs.registry.EntityId from, ecrs.registry.EntityId to) {
		auto component = failed ? null : context.addComponent!(Link, unique)(from);
		if (component is null) failed = true;
		else component.related[0] = to;
	}
	void tag(T)(ecrs.registry.EntityId entity) {
		if (!failed && context.addComponent!T(entity) is null) failed = true;
	}
	ecrs.registry.EntityId literal(const(char)* text) {
		auto entity = node(text);
		tag!IntLiteral(entity);
		return entity;
	}
	ecrs.registry.EntityId add(ecrs.registry.EntityId left, ecrs.registry.EntityId right) {
		auto entity = node("+");
		tag!AddExpr(entity);
		auto operands = failed ? null : context.addComponent!Operands(entity);
		failed |= operands is null || !operands.related.pushBack(left) || !operands.related.pushBack(right);
		return entity;
	}
	ecrs.registry.EntityId call(ecrs.registry.EntityId callee, ecrs.registry.EntityId argument) {
		auto entity = node("call");
		link!calleeUnique(entity, callee);
		link!argumentUnique(entity, argument);
		return entity;
	}
	ecrs.registry.EntityId let(const(char)* name, ecrs.registry.EntityId initializer) {
		auto entity = node(name);
		link!initUnique(entity, initializer);
		return entity;
	}

	auto intType = node("Int"), boolType = node("Bool"), predicate = node("Int -> Bool");
	link!paramUnique(predicate, intType);
	link!returnsUnique(predicate, boolType);

	auto one = let("one", literal("1"));
	auto two = let("two", literal("2"));
	auto isZero = node("isZero");
	link!annotationUnique(isZero, predicate);
	auto sum = let("sum", add(one, two));
	auto test = let("test", call(isZero, sum));
	immutable bad = let("bad", call(isZero, test));
	immutable oops = let("oops", add(test, one));
	if (failed) return 1;

	ecrs.datalog.Program program;
	scope(exit) ecrs.datalog.free(program);
	immutable intLiteral = ecrs.registry.componentId!IntLiteral();
	immutable addExpr = ecrs.registry.componentId!AddExpr();
	immutable operand = ecrs.registry.componentId!Operands();
	immutable initOf = ecrs.registry.componentId!(Link, initUnique)();
	immutable callee = ecrs.registry.componentId!(Link, calleeUnique)();
	immutable argument = ecrs.registry.componentId!(Link, argumentUnique)();
	immutable annotation = ecrs.registry.componentId!(Link, annotationUnique)();
	immutable parameter = ecrs.registry.componentId!(Link, paramUnique)();
	immutable returns = ecrs.registry.componentId!(Link, returnsUnique)();
	// Create component ids for the facts the datalog program derives
	immutable hasType = program.derived("types.hasType", 1);
	immutable badOperand = program.derived("types.badOperand", 0);
	immutable badArgument = program.derived("types.badArgument", 0);

	mixin(ecrs.datalog.createVariables!("entity", "type", "other", "signature", "passed"));
	auto integer = intType.asTerm;
	ecrs.datalog.Status[7] added = [
		// hasType(entity, Int) :- intLiteral(entity).
		program.addRule(hasType.withArguments(entity, integer), intLiteral.withArguments(entity)),
		// hasType(entity, Int) :- addExpr(entity).
		program.addRule(hasType.withArguments(entity, integer), addExpr.withArguments(entity)),
		// hasType(entity, type) :- annotation(entity, type).
		program.addRule(hasType.withArguments(entity, type), annotation.withArguments(entity, type)),
		// hasType(entity, type) :- init(entity, other), hasType(other, type).
		program.addRule(hasType.withArguments(entity, type), initOf.withArguments(entity, other), hasType.withArguments(other, type)),
		// hasType(entity, type) :- callee(entity, other), hasType(other, signature), returns(signature, type).
		program.addRule(hasType.withArguments(entity, type), callee.withArguments(entity, other), hasType.withArguments(other, signature), returns.withArguments(signature, type)),
		// badOperand(entity) :- operand(entity, other), not hasType(other, Int).
		program.addRule(badOperand.withArguments(entity), operand.withArguments(entity, other), hasType.withArguments(other, integer).negate),
		// badArgument(entity) :- callee(entity, signature), hasType(signature, type), parameter(type, other), argument(entity, passed), not hasType(passed, other).
		program.addRule(badArgument.withArguments(entity), callee.withArguments(entity, signature), hasType.withArguments(signature, type), parameter.withArguments(type, other), argument.withArguments(entity, passed), hasType.withArguments(passed, other).negate),
	];
	foreach (status; added)
		if (status != ecrs.datalog.Status.ok) return 1;

	// Results are read through a const view: a const read is not a change, so the next query need not re-evaluate.
	const(ecrs.context.Context)* view = &context;
	const(char)* nameOf(ecrs.registry.EntityId entity) { return (*view).getComponent!Name(entity).text; }

	immutable ecrs.registry.EntityId[7] bindings = [one, two, isZero, sum, test, bad, oops];
	foreach (binding; bindings) {
		ecrs.datalog.Atom[1] typeOf = [hasType.withArguments(binding.asTerm, type)];
		cast(void) fp.io.print(nameOf(binding), ':');
		immutable status = program.query(context, typeOf[], (solution) {
			cast(void) fp.io.print(' ', nameOf(solution[1]));
			return true;
		});
		if (status != ecrs.datalog.Status.ok) return 1;
		cast(void) fp.io.print('\n');
	}

	// An error names the binding whose initializer is ill-typed.
	bool report(size_t errors, const(char)* message) {
		ecrs.datalog.Atom[2] body = [errors.withArguments(other), initOf.withArguments(entity, other)];
		return program.query(context, body[], (solution) {
			cast(void) fp.io.print("error in ", nameOf(solution[0]), ": ", message, '\n');
			return true;
		}) == ecrs.datalog.Status.ok;
	}
	if (!report(badOperand, "an operand of + is not an Int")) return 1;
	if (!report(badArgument, "an argument does not match its parameter type")) return 1;
	return 0;
}
