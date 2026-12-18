"""Exact projection on connected edge-constraint networks.

Input vertices are 0..n-1. Each incident row is encoded as an integer
whose bit i indexes the ith incident edge in input order. A guard is a
list of signed, nonzero parameter names. Positive pins true. Guards
and edge bits live in disjoint spaces.
"""
from dataclasses import dataclass


@dataclass
class Graph:
    n: int
    edges: list[tuple[int, int]]

    def __post_init__(self):
        if self.n < 2:
            raise ValueError("at least two vertices")
        self.inc = [[] for _ in range(self.n)]
        for i, (u, v) in enumerate(self.edges):
            if not 0 <= u < self.n or not 0 <= v < self.n or u == v:
                raise ValueError("invalid edge")
            self.inc[u].append(i)
            self.inc[v].append(i)
        self.blocks = self._blocks()
        self.owner = [-1] * len(self.edges)
        tree = [[] for _ in range(self.n + len(self.blocks))]
        for b, block in enumerate(self.blocks, self.n):
            for e in block:
                self.owner[e] = b
                for v in self.edges[e]:
                    if not tree[v] or tree[v][-1] != b:
                        tree[v].append(b)
                        tree[b].append(v)
        self.tree = tree
        self.order = [0]
        self.parent = [-1] * len(tree)
        for v in self.order:
            for w in tree[v]:
                if w != self.parent[v]:
                    if w == 0 or self.parent[w] >= 0:
                        raise ValueError("block incidence cycle")
                    self.parent[w] = v
                    self.order.append(w)
        if len(self.order) != len(tree):
            raise ValueError("disconnected block tree")

    def other(self, e, v):
        x, y = self.edges[e]
        return x if v == y else y

    def _blocks(self):
        """Iterative edge-stack DFS. Parent tests use edge identity."""
        disc, low, parent = ([-1] * self.n for _ in range(3))
        disc[0] = low[0] = 0
        now = 1
        todo = [[0, 0]]
        path, blocks = [], []
        while todo:
            v, j = todo[-1]
            if j == len(self.inc[v]):
                todo.pop()
                if parent[v] >= 0:
                    u = self.other(parent[v], v)
                    low[u] = min(low[u], low[v])
                    if low[v] >= disc[u]:
                        block = []
                        while True:
                            e = path.pop()
                            block.append(e)
                            if e == parent[v]:
                                break
                        blocks.append(block)
                continue
            e = self.inc[v][j]
            todo[-1][1] += 1
            if e == parent[v]:
                continue
            u = self.other(e, v)
            if disc[u] == -1:
                path.append(e)
                parent[u] = e
                disc[u] = low[u] = now
                now += 1
                todo.append([u, 0])
            elif disc[u] < disc[v]:
                path.append(e)
                low[v] = min(low[v], disc[u])
        if now != self.n or path:
            raise ValueError("connected graph required")
        return blocks


def _fixed_rows(rows, degree):
    """Validate a set of distinct rows with no Hamming-neighbor pair."""
    found = set()
    for x in rows:
        if x < 0 or x.bit_length() > degree or x in found:
            raise ValueError("invalid or duplicate row")
        if any(x ^ (1 << j) in found for j in range(degree)):
            raise ValueError("neighboring forbidden rows")
        found.add(x)
    return found


def fixed(graph, forbidden):
    """Return True iff some edge assignment avoids all forbidden rows."""
    if len(forbidden) != graph.n:
        raise ValueError("missing vertex")
    checked = [_fixed_rows(rows, len(graph.inc[v])) for v, rows in enumerate(forbidden)]
    labels = [0] * len(graph.tree)
    for u in reversed(graph.order):
        if u >= graph.n:
            label = (len(graph.tree[u]) - 1) & 1
            for v in graph.tree[u]:
                if v != graph.parent[u]:
                    label ^= labels[v]
            labels[u] = label
            continue
        parity = {b: 0 for b in graph.tree[u]}
        counts = [0, 0]
        for row in checked[u]:
            for b in parity:
                parity[b] = 0
            for j, e in enumerate(graph.inc[u]):
                parity[graph.owner[e]] ^= (row >> j) & 1
            if all(b == graph.parent[u] or x == labels[b] for b, x in parity.items()):
                counts[parity[graph.parent[u]] if u else 0] += 1
        width = len(graph.inc[u]) - len(graph.tree[u])
        label = int(counts[1] > counts[0])
        if counts[label].bit_length() <= width or counts[label] != 1 << width:
            return True
        labels[u] = label
    return False


def _basis(vectors):
    pivots, result = {}, []
    for row in vectors:
        x = row
        while x:
            p = x.bit_length() - 1
            if p not in pivots:
                pivots[p] = x
                result.append(row)
                break
            x ^= pivots[p]
    return result


def constant_one(cubes):
    """Is the XOR of cube indicators identically one? Repeated terms are legal."""
    # Include 1 so a reachable row of odd popcount certifies a root.
    allow = {}
    all_rows = (1 << (len(cubes)+1)) - 1
    for i, cube in enumerate(cubes):
        for lit in cube:
            if not lit:
                raise ValueError("zero literal")
            masks = allow.setdefault(abs(lit), [all_rows, all_rows])
            masks[int(lit < 0)] &= ~(1 << i)
    space = [all_rows]
    for var in sorted(allow):
        space = _basis(x & mask for x in space for mask in allow[var])
    return all(x.bit_count() % 2 == 0 for x in space)


def _validate(graph, forbidden):
    if len(forbidden) != graph.n:
        raise ValueError("missing vertex")
    tables = []
    for v, entries in enumerate(forbidden):
        d = len(graph.inc[v])
        table = {}
        for row, guard in entries:
            if row < 0 or row.bit_length() > d:
                raise ValueError("row outside local cube")
            cube = frozenset(guard)
            if 0 in cube or any(-x in cube for x in cube):
                raise ValueError("inconsistent guard")
            for earlier, guards in table.items():
                if (row ^ earlier).bit_count() <= 1:
                    for prior in guards:
                        if not any(-x in prior for x in cube):
                            raise ValueError("compatible guards on same or adjacent rows")
            table.setdefault(row, set()).add(cube)
        tables.append(table)
    return tables


def guarded(graph, forbidden):
    """Exact projection with arbitrary shared parameters on one block.

    For a fixed vertex and edge row, its external guards must be
    pairwise disjoint. Adjacent rows must have incompatible guards.
    """
    if len(graph.blocks) != 1:
        raise ValueError("need one block")
    tables = _validate(graph, forbidden)
    zero_rows = []
    for v, table in enumerate(tables):
        d = len(graph.inc[v])
        terms = [cube for cubes in table.values() for cube in cubes]
        w = max((len(c) for c in terms), default=0)
        mass = sum(1 << (w-len(c)) for c in terms)
        if mass != 1 << (w+d-1):
            return True
        zero_rows.extend(table.get(0, ()))
    return not constant_one(zero_rows)


# A polynomial is an XOR of signed cube indicators. Sets implement
# exact cancellation of syntactically identical terms.
ONE = {frozenset()}


def _product(left, right):
    out = set()
    for a in left:
        for b in right:
            if not any(-lit in b for lit in a):
                out.symmetric_difference_update((a | b,))
    return out


def across(graph, forbidden):
    """Arbitrary parameters. At most three incident edge blocks per vertex.

    Purely additive label growth for two blocks, a smaller-child recurrence
    for three. See projection.md for the parameterized complexity theorem.
    """
    tables = _validate(graph, forbidden)
    if any(len(graph.tree[v]) > 3 for v in range(graph.n)):
        raise ValueError("at most three edge blocks per vertex")
    weights = [1] * len(graph.tree)
    labels = [set() for _ in graph.tree]
    for u in reversed(graph.order):
        parent = graph.parent[u]
        children = [w for w in graph.tree[u] if w != parent]
        weights[u] += sum(weights[w] for w in children)
        if u >= graph.n:
            label = ONE.copy() if len(children) & 1 else set()
            for w in children:
                label ^= labels[w]
            labels[u] = label
            continue
        table = tables[u]
        blocks = graph.tree[u]
        owners = [graph.owner[e] for e in graph.inc[u]]
        d = len(owners)
        if len(table).bit_length() <= d - len(blocks):
            return True  # fewer listed rows than even one full fiber
        pivots = {b: 1 << owners.index(b) for b in blocks}
        choices = {b: labels[b] for b in children}

        def lookup(row):
            return table.get(row, set())

        def off(base):
            a = lookup(base | pivots[parent])
            b = lookup(base | pivots[children[0]])
            return a ^ b ^ _product(a, b)

        if parent >= 0:
            if not children:
                label = lookup(pivots[parent])
            else:
                children.sort(key=lambda w: weights[w], reverse=True)
                shift = off(0)
                label = labels[children[0]] ^ shift
                if len(children) == 2:
                    light = children[1]
                    label ^= _product(labels[light], shift ^ off(pivots[light]))
            labels[u] = label
            choices[parent] = label
        # Test only the predicted parity fibers, for all parameter values.
        for row in range(1 << d):
            condition = ONE
            for b in blocks:
                bit = sum((row >> j) & 1 for j, group in enumerate(owners) if b == group) & 1
                equal = choices[b] if bit else ONE ^ choices[b]
                condition = _product(condition, equal)
                if not condition:
                    break
            missing = _product(condition, ONE ^ lookup(row))
            if missing and not constant_one(list(ONE ^ missing)):
                return True
    return False
