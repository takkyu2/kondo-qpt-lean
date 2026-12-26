#!/usr/bin/env python3
"""Check the local module graph before Lake or a direct trial build."""
from graphlib import TopologicalSorter, CycleError
from pathlib import Path
import sys


def read_imports(path):
    text = path.read_text()
    if not text.startswith("module\n"):
        raise SystemExit(f"{path} must use module")
    deps = set()
    for ln in text.splitlines():
        head = ln.split()
        if not head:
            continue
        if head[0] == "public":
            head = head[1:]
        if head[:1] == ["import"]:
            deps.update(head[1:])
    return deps


root = Path(__file__).resolve().parents[1]
files = sorted((root / "Kondo").glob("*.lean"))
graph = {"Kondo." + path.stem: read_imports(path) for path in files}
graph["Solution"] = read_imports(root / "Solution.lean")
if read_imports(root / "Challenge.lean") != {"Mathlib"}:
    raise SystemExit("Challenge must depend only on Mathlib")
for mod, imported in graph.items():
    extra = imported - graph.keys() - {"Mathlib"}
    if extra:
        raise SystemExit(f"{mod} has unknown imports {sorted(extra)}")
try:
    order = tuple(TopologicalSorter(graph).static_order())
except CycleError as err:
    raise SystemExit("cyclic imports: " + " -> ".join(err.args[1])) from None

reach = {"Solution"}
for mod in reversed(order):
    if mod in reach:
        reach.update(graph.get(mod, ()))
orphans = sorted(graph.keys() - reach)
if orphans and "--trial" not in sys.argv:
    raise SystemExit(f"unreachable from Solution: {orphans}")
print(f"{len(files)} Kondo modules, graph acyclic, {len(orphans)} outside Solution")
