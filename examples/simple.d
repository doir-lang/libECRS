/// A minimal tour of the public API: component registration, entities and components, and printing them through `ecrs.schedules` system combinators.
module examples.simple;

static import ecrs.context;
import ecrs.context : addComponent, addEntity, getComponent, getStorage, hasComponent, removeEntity;
static import ecrs.registry;
static import ecrs.schedules;
static import ecrs.storage;
import ecrs.storage : slotOwnersOf;
static import fp.io;

private struct Size { float width, height; }

private bool printSize(ref ecrs.context.Context context, ecrs.registry.EntityId entity) @nogc nothrow {
	if (!context.hasComponent!Size(entity)) return true; // the reserved entity 0 has none
	auto component = context.getComponent!Size(entity);
	return !fp.io.print(entity, ": ", component.width, ", ", component.height, '\n').isNull;
}

private bool printOwner(ref ecrs.context.Context, ref const(ecrs.registry.EntityId) entity) @nogc nothrow {
	if (entity == ecrs.registry.invalidEntity) return true;
	return !fp.io.print("owns a Size: ", entity, '\n').isNull;
}

extern(C) int main() {
	if (!ecrs.registry.register!(Size, int, float)()) return 1;
	scope(exit) ecrs.registry.free();

	cast(void) fp.io.print("int component id: ", ecrs.registry.idOf("int"), '\n');
	cast(void) fp.io.print("int component size: ", ecrs.registry.elementSizeOf(ecrs.registry.componentId!int()), '\n');

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);

	// Each step can fail only by running out of memory, which a real program would handle.
	immutable Size[3] sizes = [Size(1, 2), Size(3, 4), Size(5, 6)];
	ecrs.registry.EntityId[3] entities;
	foreach (i, position; sizes) {
		entities[i] = context.addEntity();
		if (entities[i] == ecrs.registry.invalidEntity) return 1;
		auto component = context.addComponent!Size(entities[i]);
		if (component is null) return 1;
		*component = position;
	}
	if (!context.removeEntity(entities[1])) return 1;

	// Compose a per-entity system with a slice system over the storage's owner list.
	auto owners = (*context.getStorage!Size()).slotOwnersOf;
	auto report = ecrs.schedules.sequential(
		ecrs.schedules.sequential!printSize(),
		ecrs.schedules.sequential!printOwner(owners),
	);
	if (!report(context)) return 1;
	return 0;
}
