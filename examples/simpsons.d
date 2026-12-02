/// The classic Datalog family example over the Simpsons: parenthood as a relation component, grandparents and ancestors derived by rules, founders by negation, and marriage as a symmetric relation.
module examples.simpsons;

static import ecrs.context;
import ecrs.context : addComponent, addEntity, ensureComponent, getComponent;
static import ecrs.datalog;
import ecrs.datalog : addRule, derived, negate, query, withArguments;
static import ecrs.registry;
import ecrs.registry : setRelationTraits;
static import ecrs.relation;
import ecrs.relation : asTerm;
static import fp.dynarray;
import fp.dynarray : pushBack;
static import fp.io;

private struct Name { const(char)* text; }
private struct Person {}
private alias Parents = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
private alias Spouse = ecrs.relation.Relation!1;

private enum : size_t { abraham, mona, clancy, jackie, homer, marge, patty, selma, bart, lisa, maggie, ling, familySize }

private immutable const(char)*[familySize] names = ["Abraham", "Mona", "Clancy", "Jackie", "Homer", "Marge", "Patty", "Selma", "Bart", "Lisa", "Maggie", "Ling"];

// Prints `label`, then the name each solution of `body` binds variable `var` to.
private bool list(const(char)* label, ref ecrs.datalog.Program program, ref ecrs.context.Context context, size_t variable, const(ecrs.datalog.Atom)[] body...) {
	const(ecrs.context.Context)* view = &context; // a const read is not a change, so the next query need not re-evaluate
	cast(void) fp.io.print(label, ':');
	immutable status = program.query(context, body, (b) {
		cast(void) fp.io.print(' ', (*view).getComponent!Name(b[variable]).text);
		return true;
	});
	cast(void) fp.io.print('\n');
	return status == ecrs.datalog.Status.ok;
}

extern(C) int main() {
	scope(exit) ecrs.registry.free();
	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);

	ecrs.registry.EntityId[familySize] family;
	foreach (i, ref entity; family) {
		entity = context.addEntity();
		if (entity == ecrs.registry.invalidEntity || context.addComponent!Person(entity) is null) return 1;
		auto name = context.addComponent!Name(entity);
		if (name is null) return 1;
		name.text = names[i];
	}

	// Each step can fail only by running out of memory, which a real program would handle more gracefully.
	bool parents(size_t child, size_t[] of...) {
		auto component = context.ensureComponent!Parents(family[child]);
		if (component is null) return false;
		foreach (parent; of)
			if (!component.related.pushBack(family[parent])) return false;
		return true;
	}
	bool marry(size_t spouse, size_t partner) {
		auto component = context.addComponent!Spouse(family[spouse]);
		if (component is null) return false;
		component.related[0] = family[partner];
		return true;
	}
	if (!parents(homer, abraham, mona) || !parents(marge, clancy, jackie) || !parents(patty, clancy, jackie) || !parents(selma, clancy, jackie)
		|| !parents(bart, homer, marge) || !parents(lisa, homer, marge) || !parents(maggie, homer, marge) || !parents(ling, selma))
		return 1;
	if (!marry(abraham, mona) || !marry(clancy, jackie) || !marry(homer, marge)) return 1;

	// Each marriage is stored once; the trait makes queries read it both ways.
	immutable spouse = ecrs.registry.componentId!Spouse();
	spouse.setRelationTraits(ecrs.registry.RelationTrait.symmetric);

	ecrs.datalog.Program program;
	scope(exit) ecrs.datalog.free(program);
	immutable parent = ecrs.registry.componentId!Parents();
	immutable person = ecrs.registry.componentId!Person();
	// Create component ids for the facts the datalog program derives
	immutable grandparent = program.derived("simpsons.grandparent", 1);
	immutable ancestor = program.derived("simpsons.ancestor", 1);
	immutable hasParent = program.derived("simpsons.hasParent", 0);
	immutable founder = program.derived("simpsons.founder", 0);
	immutable parentInLaw = program.derived("simpsons.parentInLaw", 1);

	mixin(ecrs.datalog.createVariables!("subject", "relative", "other"));
	ecrs.datalog.Status[6] added = [
		// grandparent(subject, other) :- parent(subject, relative), parent(relative, other).
		program.addRule(grandparent.withArguments(subject, other), parent.withArguments(subject, relative), parent.withArguments(relative, other)),
		// ancestor(subject, relative) :- parent(subject, relative).   ancestor(subject, other) :- parent(subject, relative), ancestor(relative, other).
		program.addRule(ancestor.withArguments(subject, relative), parent.withArguments(subject, relative)),
		program.addRule(ancestor.withArguments(subject, other), parent.withArguments(subject, relative), ancestor.withArguments(relative, other)),
		// founder(subject) :- person(subject), not hasParent(subject).
		program.addRule(hasParent.withArguments(subject), parent.withArguments(subject, relative)),
		program.addRule(founder.withArguments(subject), person.withArguments(subject), hasParent.withArguments(subject).negate),
		// parentInLaw(subject, other) :- spouse(subject, relative), parent(relative, other).
		program.addRule(parentInLaw.withArguments(subject, other), spouse.withArguments(subject, relative), parent.withArguments(relative, other)),
	];
	foreach (status; added)
		if (status != ecrs.datalog.Status.ok) return 1;

	if (!list("Bart's grandparents", program, context, 1, grandparent.withArguments(family[bart].asTerm, relative))
		|| !list("Lisa's ancestors", program, context, 1, ancestor.withArguments(family[lisa].asTerm, relative))
		|| !list("Jackie's descendants", program, context, 0, ancestor.withArguments(subject, family[jackie].asTerm))
		|| !list("Founders", program, context, 0, founder.withArguments(subject))
		|| !list("Marge's spouse", program, context, 1, spouse.withArguments(family[marge].asTerm, relative))
		|| !list("Marge's parents-in-law", program, context, 1, parentInLaw.withArguments(family[marge].asTerm, relative))
		|| !list("Homer's parents-in-law", program, context, 1, parentInLaw.withArguments(family[homer].asTerm, relative)))
		return 1;
	return 0;
}
