"""Projection to signed q-Horn with an ordinary resolution proof on failure."""
from collections import deque
from dataclasses import dataclass
import sys

from reference.dimacs import Formula, parse


@dataclass
class Answer:
    model: list[int] | None  # one signed literal per variable if SAT
    proof: list[tuple[str, int]]  # zero-based input rows, signed resolution pivots
    projected: int
    guards: int
    trials: int


def dedup(row, seen, tick):
    """An empty list represents false. None represents a tautology."""
    out = []
    for x in row:
        if seen[-x] == tick:
            return None
        if seen[x] != tick:
            out.append(x)
            seen[x] = tick
    return out


def node(x):
    return 2 * (abs(x) - 1) + int(x < 0)


def literal(v):
    return (1 + v // 2) * (-1 if v % 2 else 1)


class Implications:
    """Paired arcs for binary clauses with optional provenance."""

    def __init__(self, k):
        self.g = [[] for _ in range(2 * k)]

    def add(self, x, y, row=-1):
        self.g[node(-x)].append((node(y), row))
        self.g[node(-y)].append((node(x), row))

    def at_most_one(self, row):
        prev = 0
        for i, x in enumerate(row):
            if prev:
                self.add(-prev, -x)
            if i + 1 < len(row):
                self.g.extend([[], []])
                curr = len(self.g) // 2
                self.add(-x, curr)
                if prev:
                    self.add(-prev, curr)
                prev = curr

    def components(self):
        """Kosaraju with transpose neighbors supplied by contraposition."""
        g = self.g
        seen, order = bytearray(len(g)), []
        for start in range(len(g)):
            if seen[start]:
                continue
            stack = [(start, 0)]
            seen[start] = 1
            while stack:
                v, j = stack.pop()
                if j == len(g[v]):
                    order.append(v)
                else:
                    stack.append((v, j+1))
                    u = g[v][j][0]
                    if not seen[u]:
                        stack.append((u, 0))
                        seen[u] = 1
        comp = [-1] * len(g)
        for index, start in enumerate(reversed(order)):
            if comp[start] != -1:
                continue
            comp[start] = index
            work = [start]
            while work:
                v = work.pop()
                for w, _ in g[v ^ 1]:
                    u = w ^ 1
                    if comp[u] == -1:
                        comp[u] = index
                        work.append(u)
        return comp

    def path(self, x):
        """One simple implication path x to -x inside a conflicting SCC."""
        start, target = node(x), node(-x)
        parent = [None] * len(self.g)
        parent[start] = (start, -1)
        q = deque([start])
        while parent[target] is None:
            v = q.popleft()
            for u, r in self.g[v]:
                if parent[u] is None:
                    parent[u] = (v, r)
                    q.append(u)
        rev = []
        u = target
        while u != start:
            v, r = parent[u]
            rev.append((literal(v), r))
            u = v
        path = rev[::-1]
        # Resolving with a unit edge u -> -u consumes u without leaving
        # -u behind. At that point the start literal is already refuted.
        for i, (u, _) in enumerate(path[:-1]):
            if path[i+1][0] == -u:
                return path[:i+1]
        return path


class Projection:
    """Contract opposite degree-two variables. Recover a satisfying orientation."""

    def __init__(self, f: Formula):
        self.k = k = f.variables
        self.source = f.clauses
        m = len(f.clauses)
        occurs = [[] for _ in range(2*k + 1)]
        adj = self.adj = [[] for _ in range(m)]
        seen = [0] * (2*k + 1)
        normalized = []
        for i, c in enumerate(f.clauses):
            row = dedup(c, seen, i+1)
            normalized.append(row)
            if row is not None:
                for x in row:
                    occurs[x].append(i)

        edge = [False] * (k+1)
        pure = self.pure = [0] * (k+1)
        for x in range(1, k+1):
            pos, neg = occurs[x], occurs[-x]
            if len(pos) == len(neg) == 1:
                a, b = pos[0], neg[0]
                adj[a].append((b, x))
                adj[b].append((a, -x))
                edge[x] = True
            elif not pos or not neg:
                pure[x] = x if pos else -x

        visited = bytearray(m)
        tree_edge = bytearray(k+1)
        self.parts = []
        self.rows, self.lifts = [], []
        for s, initial in enumerate(normalized):
            if initial is None or visited[s]:
                continue
            visited[s] = 1
            tree = [(s, 0)]
            chord, pure_root, outside = None, None, []
            for v, _ in tree:  # grow the queue in discovery order
                for u, x in adj[v]:
                    if not visited[u]:
                        tree.append((u, x))
                        tree_edge[abs(x)] = 1
                        visited[u] = 1
                    elif not tree_edge[abs(x)]:
                        chord = (v, x)
                for x in normalized[v]:
                    if pure[abs(x)]:
                        pure_root = v
                    elif not edge[abs(x)]:
                        outside.append(x)
            self.parts.append((tree, chord, pure_root))
            if chord is None and pure_root is None:
                merged = dedup(outside, seen, m + 1 + s)
                if merged is not None:
                    self.rows.append(merged)
                    self.lifts.append(tree)

        virtual = Implications(k)
        for row in self.rows:
            virtual.at_most_one(row)
        comp = virtual.components()
        h = self.weight = [0] * (2*k + 1)
        for v in range(1, k+1):
            a, b = comp[node(v)], comp[node(-v)]
            h[v] = int(a > b) - int(a < b)
            h[-v] = -h[v]
        # Keep at most two neutral literals per clause by choosing global guards.
        self.guards = []
        chosen = bytearray(k+1)
        for row in self.rows:
            count = 0
            for x in row:
                v = abs(x)
                if h[x] or chosen[v]:
                    continue
                if count < 2:
                    count += 1
                else:
                    chosen[v] = 1
                    self.guards.append(v)

    def extend(self, assignment):
        val = assignment[:]
        for v in range(1, self.k+1):
            if self.pure[v]:
                val[v] = self.pure[v]
        seen = bytearray(len(self.source))
        for tree, chord, root in self.parts:
            avoid = 0
            if chord is not None:
                root, x = chord
                avoid = abs(x)
                val[avoid] = x
            elif root is None:
                # A true external literal covers the root. Ignore placeholder
                # values on contracted edges. A discarded tautology also works.
                for v, _ in tree:
                    for u, x in self.adj[v]:
                        val[abs(x)] = 0
                root = next(v for v, _ in tree if any(val[abs(x)] == x for x in self.source[v]))
            q = [root]
            seen[root] = 1
            for v in q:
                for u, x in self.adj[v]:
                    if not seen[u] and abs(x) != avoid:
                        seen[u] = 1
                        val[abs(x)] = -x
                        q.append(u)
        return val[1:]


def trial(p, pins):
    """Run the linear signed q-Horn grammar after assigning all guards."""
    k, weight, rows = p.k, p.weight, p.rows
    ready = deque()
    waiting = [[] for _ in range(k+1)]
    missing, output = [0] * len(rows), [None] * len(rows)
    for r, c in enumerate(rows):
        if any(pins[abs(x)] == x for x in c):
            continue
        heads = []
        for x in c:
            if pins[abs(x)]:
                continue
            if weight[x] < 0:
                waiting[abs(x)].append(r)
                missing[r] += 1
            else:
                heads.append(x)
        output[r] = heads
        if not missing[r]:
            ready.append(r)

    real = Implications(k)
    done, fired = bytearray(k+1), []
    while ready:
        r = ready.popleft()
        heads = output[r]
        if not heads:
            return None, (r, None, fired)
        a = heads[0]
        if not weight[a]:
            real.add(a, heads[-1], r)
            continue
        v = abs(a)
        if not done[v]:
            fired.append((a, r))
            done[v] = 1
            for rr in waiting[v]:
                missing[rr] -= 1
                if not missing[rr]:
                    ready.append(rr)

    comp = real.components()
    val = pins[:]
    for v in range(1, k+1):
        if val[v]:
            continue
        if weight[v]:
            val[v] = weight[v] * v * (1 if done[v] else -1)
        else:
            a, b = comp[node(v)], comp[node(-v)]
            if a == b:
                return None, (None, (real.path(v), real.path(-v)), fired)
            val[v] = v if a > b else -v
    return p.extend(val), None


def refute(p, pins, conflict, proof):
    """Append one branch proof. Its conclusion contains only false guard literals."""
    needed = bytearray(p.k+1)
    guard = [0] * (p.k+1)

    def expand(r):
        for i, (c, pivot) in enumerate(p.lifts[r]):
            proof.append(("i", c))
            if i:
                proof.append(("r", pivot))
        for x in p.rows[r]:
            v = abs(x)
            if pins[v]:
                guard[v] = x
            elif p.weight[x] < 0:
                needed[v] = 1

    empty, paths, fired = conflict
    if empty is not None:
        expand(empty)
    else:
        for path in paths:
            for i, (source, r) in enumerate(path):
                expand(r)
                if i:
                    proof.append(("r", source))
        proof.append(("r", -paths[0][0][0]))
    for a, r in reversed(fired):
        if needed[abs(a)]:
            expand(r)
            proof.append(("r", -a))
    return guard


def solve(f: Formula, certificate=True):
    """General SAT. Optional proof materialization can take exponential space."""
    p = Projection(f)
    pins = [0] * (p.k+1)
    choices = p.guards
    stack, proof, trials = [], [], 0
    depth = 0
    while True:
        while depth < len(choices):
            x = choices[depth]
            pins[x] = -x
            stack.append((len(proof), None, 0))
            depth += 1
        model, failure = trial(p, pins)
        trials += 1
        if model is not None:
            return Answer(model, [], len(p.rows), len(choices), trials)
        residual = refute(p, pins, failure, proof) if certificate else None
        while depth:
            x = choices[depth-1]
            mark, left, middle = stack[-1]
            if pins[x] < 0 and (not certificate or residual[x]):
                stack[-1] = (mark, residual, len(proof))
                pins[x] = x
                break
            if pins[x] > 0 and certificate:
                if not residual[x]:
                    del proof[mark:middle]
                else:
                    proof.append(("r", x))
                    residual[x] = 0
                    for i, lit in enumerate(left):
                        if lit and i != x:
                            residual[i] = lit
            stack.pop()
            pins[x] = 0
            depth -= 1
        else:
            return Answer(None, proof, len(p.rows), len(choices), trials)


if __name__ == "__main__":
    from .verify import verify
    formula = parse(sys.stdin.buffer.read())
    ans = solve(formula)
    verify(formula, ans.model, ans.proof)
    print("SAT" if ans.model is not None else "UNSAT")
    if ans.model is not None:
        print("v", *ans.model, 0)
    for op, arg in ans.proof:
        print(op, arg)
