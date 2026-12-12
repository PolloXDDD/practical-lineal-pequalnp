"""Exact CNF decision by negative reachability from unmatched clauses.

Run from the repository root with python3 -m research.reductions.paths.
See README.md for the projection proof and its exponential obstruction.
"""
import argparse
import json
import sys
from dataclasses import asdict, dataclass

from reference.dimacs import Formula, parse


@dataclass
class Stats:
    roots: int = 0
    contested: int = 0
    components: int = 0
    nodes: int = 0
    branches: int = 0
    forced: int = 0
    binary: int = 0
    walks: int = 0
    walk_literals: int = 0
    depth: int = 0
    match_literals: int = 0
    dag_literals: int = 0
    climbs: int = 0
    resource_sat: int = 0
    resource_unsat: int = 0
    resource_open: int = 0


def matching(f: Formula, stats: Stats | None = None) -> tuple[list[int], list[int]]:
    """One augmenting BFS per clause, processing literals in input order."""
    k = f.variables
    pivot = [0] * len(f.clauses)  # signed literal matched to each clause or 0
    owner = [-1] * (k + 1)       # clause matched to each variable or -1
    count = 0
    parent = [-1] * (k + 1)
    incoming = [0] * (k + 1)
    mark = [-1] * (k + 1)
    for start in range(len(f.clauses)):
        if count == k:
            break
        queue = [start]
        head = 0
        end = 0
        while head < len(queue) and not end:
            c = queue[head]
            head += 1
            for lit in f.clauses[c]:
                if stats is not None:
                    stats.match_literals += 1
                x = abs(lit)
                if mark[x] == start:
                    continue
                mark[x] = start
                parent[x] = c
                incoming[x] = lit
                if owner[x] == -1:
                    end = x
                    break
                queue.append(owner[x])
        if end:
            count += 1
            while end:
                c = parent[end]
                old = pivot[c]
                pivot[c] = incoming[end]
                owner[end] = c
                end = abs(old)
    return pivot, owner


def consistent(g: list[list[int]], reverse: list[list[int]]) -> bool:
    """Iterative Kosaraju on a 2-SAT implication graph."""
    seen = [False] * len(g)
    order = []
    for start in range(len(g)):
        if seen[start]:
            continue
        seen[start] = True
        stack = [(start, 0)]
        while stack:
            x, i = stack[-1]
            if i == len(g[x]):
                order.append(x)
                stack.pop()
            else:
                y = g[x][i]
                stack[-1] = (x, i + 1)
                if not seen[y]:
                    seen[y] = True
                    stack.append((y, 0))
    label = [-1] * len(g)
    for start in reversed(order):
        if label[start] != -1:
            continue
        label[start] = start
        todo = [start]
        while todo:
            for y in reverse[todo.pop()]:
                if label[y] == -1:
                    label[y] = start
                    todo.append(y)
    return all(label[i] != label[i + 1] for i in range(0, len(g), 2))


class Projection:
    def __init__(self, f: Formula, *, diagnostics: bool = True):
        self.stats = Stats() if diagnostics else None
        self.k = f.variables
        self._seen = [0] * (self.k + 1)
        self._pos = [False] * (self.k + 1)
        # Vertex zero is the current root of the dominator tree.
        self._parent = [0] * (self.k + 1)
        self._jump = [0] * (self.k + 1)
        self._depth = [0] * (self.k + 1)
        self.pivot, self.owner = matching(f, self.stats)
        self.roots = [c for c, lit in enumerate(self.pivot) if not lit]
        self.pin = [0] * (self.k + 1)  # +1 for a terminal, -1 for forbidden
        self.clauses = [
            [-lit if self.owner[abs(lit)] >= 0 and
             self.pivot[self.owner[abs(lit)]] < 0 else lit for lit in clause]
            for clause in f.clauses
        ]
        self.shared = self._contested()
        self.groups = self._groups()
        if self.stats:
            self.stats.roots = len(self.roots)
            self.stats.contested = sum(self.shared)
            self.stats.components = len(self.groups)

    def _lca(self, x: int, y: int) -> int:
        """LCA in the growing dominator tree, with one extra jump per vertex."""
        depth, parent, jump = self._depth, self._parent, self._jump
        if depth[x] < depth[y]:
            x, y = y, x
        while depth[x] > depth[y]:
            x = jump[x] if depth[jump[x]] >= depth[y] else parent[x]
            if self.stats:
                self.stats.climbs += 1
        while x != y:
            up = jump if jump[x] != jump[y] else parent
            x, y = up[x], up[y]
            if self.stats:
                self.stats.climbs += 1
        return x

    def _exits(self, order: list[int]) -> None:
        """Filter positive exits x that require following a negative edge to x."""
        seen, pos = self._seen, self._pos
        depth, parent, jump = self._depth, self._parent, self._jump
        for c in order:
            x = abs(self.pivot[c])
            if x:
                parent[x] = -1
                pos[x] = False
        for c in reversed(order):
            u = abs(self.pivot[c])
            if u:
                p = parent[u]
                assert p >= 0
                depth[u] = 1 + depth[p]
                a, b = jump[p], jump[jump[p]]
                jump[u] = b if depth[p] - depth[a] == depth[a] - depth[b] else p
                seen[u] = 3  # finished in topological order
            if self.stats:
                self.stats.dag_literals += len(self.clauses[c])
            for lit in self.clauses[c]:
                if lit < 0:
                    x = -lit
                    if seen[x]:
                        parent[x] = u if parent[x] == -1 else self._lca(parent[x], u)
                elif seen[lit] and lit != u and not pos[lit]:
                    # A later vertex cannot dominate u.
                    if seen[lit] != 3 or self._lca(lit, u) != lit:
                        pos[lit] = True

    def walk(self, r: int, *, exits: bool = False) -> tuple[list[tuple[int, bool, bool]], bool]:
        """Return (variable, negative reachability, positive exit) in DFS order.
        Only an acyclic walk with exits=True needs exact positive feasibility.
        """
        seen, pos = self._seen, self._pos
        touched = []
        cycle = False
        order = []
        stack = [(r, 0)]
        while stack:
            c, i = stack[-1]
            if i == len(self.clauses[c]):
                if self.stats:
                    self.stats.walk_literals += i
                if exits:
                    order.append(c)
                if c != r:
                    seen[abs(self.pivot[c])] = 2
                stack.pop()
                continue
            lit = self.clauses[c][i]
            stack[-1] = (c, i + 1)
            if lit > 0:
                # A matched node's own positive literal is on its path.
                if self.owner[lit] != c and not pos[lit]:
                    if not seen[lit]:
                        touched.append(lit)
                    pos[lit] = True
                continue
            x = -lit
            if self.pin[x] > 0:
                continue
            if seen[x] == 1:
                cycle = True
            elif not seen[x]:
                if not pos[x]:
                    touched.append(x)
                assert self.owner[x] >= 0
                seen[x] = 1
                stack.append((self.owner[x], 0))
        if self.stats:
            self.stats.walks += 1
        if exits and not cycle and any(seen[x] and pos[x] for x in touched):
            self._exits(order)
        result = [(x, bool(seen[x]), pos[x]) for x in touched]
        for x in touched:
            seen[x], pos[x] = 0, False
        return result, cycle

    def _contested(self) -> list[bool]:
        """Conservative superset. Count different roots, not different paths."""
        neg_root = [-1] * (self.k + 1)
        pos_root = [-1] * (self.k + 1)
        shared = [False] * (self.k + 1)
        for r in self.roots:
            for x, neg, pos in self.walk(r)[0]:
                if (neg and pos_root[x] != -1) or (pos and neg_root[x] != -1):
                    shared[x] = True
                if neg:
                    neg_root[x] = r
                if pos:
                    pos_root[x] = r
        return shared

    def scope(self, entries: list[tuple[int, bool, bool]]) -> list[int]:
        return [x for x, _, _ in entries if self.shared[x] and self.pin[x] == 0]

    def _groups(self) -> list[list[int]]:
        """Union roots sharing any contested variable without storing scopes."""
        parent = list(range(len(self.roots)))
        size = [1] * len(parent)
        first = [-1] * (self.k + 1)

        def find(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        for i, r in enumerate(self.roots):
            for x in self.scope(self.walk(r)[0]):
                if first[x] < 0:
                    first[x] = i
                else:
                    a, b = find(i), find(first[x])
                    if a != b:
                        if size[a] > size[b]:
                            a, b = b, a
                        parent[a] = b
                        size[b] += size[a]
        groups = [[] for _ in self.roots]
        for i, r in enumerate(self.roots):
            groups[find(i)].append(r)
        return [group for group in groups if group]

    def query(self, r: int) -> tuple[bool, list[int], int]:
        """Support at current pins, possible extra terminals, residual arity."""
        entries, cycle = self.walk(r, exits=True)
        width = len(self.scope(entries))
        if cycle:
            return True, [], width
        options = []
        for x, _, pos in entries:
            if not pos or self.pin[x] < 0:
                continue
            if self.pin[x] > 0 or not self.shared[x]:
                return True, [], width
            options.append(x)
        return False, options, width

    def binary(self, roots: list[int]) -> bool:
        """Called only if every residual relation depends on at most two bits."""
        if self.stats:
            self.stats.binary += 1
        g = [[] for _ in range(2 * (self.k + 1))]
        reverse = [[] for _ in g]
        for r in roots:
            free = self.scope(self.walk(r)[0])
            assert len(free) <= 2
            for mask in range(1 << len(free)):
                forbidden = []
                for i, x in enumerate(free):
                    bit = (mask >> i) & 1
                    self.pin[x] = 1 if bit else -1
                    forbidden.append(2 * x + bit)
                ok, _, _ = self.query(r)
                for x in free:
                    self.pin[x] = 0
                if not ok:
                    if not free:
                        return False
                    for src in forbidden:
                        dst = (forbidden[-1] if src == forbidden[0] else forbidden[0]) ^ 1
                        g[src].append(dst)
                        reverse[dst].append(src)
        return consistent(g, reverse)

    def resources(self, roots: list[int]) -> bool | None:
        """Try to match disjoint positive rows subject to binary exclusions."""
        if len(roots) < 2:
            return None
        owned = [False] * (self.k + 1)
        choices = []
        edges = []
        for r in roots:
            ok, options, width = self.query(r)
            if ok:
                # Recognize exactly the predicate "not both selected".
                if width != 2:
                    return None
                x, y = self.scope(self.walk(r)[0])
                for a, b in ((1, 0), (0, 1), (1, 1)):
                    self.pin[x], self.pin[y] = a, b
                    valid = self.query(r)[0]
                    self.pin[x] = self.pin[y] = 0
                    if valid == bool(a and b):
                        return None
                edges.append((min(x, y), max(x, y)))
            else:
                # Every option must retain an exit even with the entire scope selected.
                if not options or any(owned[x] for x in options):
                    return None
                scope = self.scope(self.walk(r)[0])
                for x in scope:
                    self.pin[x] = 1
                entries, cycle = self.walk(r, exits=True)
                assert not cycle
                guaranteed = sum(pos and self.pin[x] > 0 for x, _, pos in entries)
                for x in scope:
                    self.pin[x] = 0
                if guaranteed != len(options):
                    return None
                for x in options:
                    owned[x] = True
                choices.append(options)
        if not choices or not edges:
            return None

        def cover(labels, count):
            if count < len(choices):
                return False
            rows = [[labels[x] for x in row] for row in choices]
            return all(matching(Formula(count, rows), self.stats)[0])

        # Variables outside the rows can be left unselected.
        g = [[] for _ in owned]
        previous = None
        for x, y in sorted(edges):
            if owned[x] and owned[y] and previous != (x, y):
                g[x].append(y)
                g[y].append(x)
            previous = x, y

        # At most one representative per connected component is sufficient.
        labels = [0] * len(g)
        count = 0
        for x in range(1, len(g)):
            if not owned[x] or labels[x]:
                continue
            count += 1
            labels[x] = count
            todo = [x]
            while todo:
                for y in g[todo.pop()]:
                    if not labels[y]:
                        labels[y] = count
                        todo.append(y)
        if cover(labels, count):
            if self.stats:
                self.stats.resource_sat += 1
            return True

        # At most one per clique is necessary. Greedily partition into cliques.
        labels = [0] * len(g)
        hits = [0] * len(g)
        count = 0
        for x in range(1, len(g)):
            if not owned[x] or labels[x]:
                continue
            count += 1
            labels[x] = count
            size = 1
            for y in g[x]:
                hits[y] = 1
            for y in g[x]:
                if not labels[y] and hits[y] == size:
                    labels[y] = count
                    size += 1
                    for z in g[y]:
                        hits[z] += 1
        if not cover(labels, count):
            if self.stats:
                self.stats.resource_unsat += 1
            return False
        if self.stats:
            self.stats.resource_open += 1
        return None

    def component(self, roots: list[int]) -> bool:
        trail = []
        chosen = 0
        s = self.stats
        while True:
            if s:
                s.nodes += 1
                s.depth = max(s.depth, len(trail))
            best = None
            max_width = 0
            for r in roots:
                ok, options, width = self.query(r)
                max_width = max(max_width, width)
                if not ok and (best is None or len(options) < len(best)):
                    best = options
                    if not best:
                        break
            if best is None:
                for x, _ in trail:
                    self.pin[x] = 0
                return True
            if best and chosen < len(roots):
                branch = len(best) > 1
                if branch and max_width <= 2:
                    if self.binary(roots):
                        for x, _ in trail:
                            self.pin[x] = 0
                        return True
                else:
                    x = best[0]
                    self.pin[x] = 1
                    trail.append((x, branch))
                    chosen += 1
                    if s:
                        if branch:
                            s.branches += 1
                        else:
                            s.forced += 1
                    continue
            while trail:
                x, second = trail.pop()
                if self.pin[x] > 0:
                    chosen -= 1
                self.pin[x] = 0
                if second:
                    self.pin[x] = -1
                    trail.append((x, False))
                    break
            else:
                return False

    def decide(self) -> bool:
        for group in self.groups:
            answer = self.resources(group)
            if answer is None:
                answer = self.component(group)
            if not answer:
                return False
        return True


def solve(f: Formula) -> bool:
    return Projection(f, diagnostics=False).decide()


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stats", action="store_true")
    args = cli.parse_args()
    try:
        solver = Projection(parse(sys.stdin.buffer.read()), diagnostics=args.stats)
    except ValueError as e:
        cli.error(str(e))
    sat = solver.decide()
    if args.stats:
        # These integers are computed diagnostics. Input names stay byte strings.
        if hasattr(sys, "set_int_max_str_digits"):
            sys.set_int_max_str_digits(0)
        print(json.dumps({"sat": sat, **asdict(solver.stats)}, sort_keys=True))
    else:
        print("SAT" if sat else "UNSAT")


if __name__ == "__main__":
    main()
