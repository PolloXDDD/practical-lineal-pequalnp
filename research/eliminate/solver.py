"""Exact CNF decision by lazy projection. See README.md for the scope and bounds."""
import argparse
from dataclasses import asdict, dataclass
import json
import sys

from reference.dimacs import Formula, parse


@dataclass
class Stats:
    guards: int = 0
    matching: bool = False
    nodes: int = 0
    depth: int = 0
    trials: int = 0
    replays: int = 0
    tests: int = 0
    merges: int = 0
    splits: int = 0


def normalize(f: Formula) -> Formula:
    """Remove tautologies and repeated literals, preserving first occurrence."""
    seen = [0] * (2 * f.variables + 1)
    out = []
    for i, clause in enumerate(f.clauses, 1):
        row = []
        for p in clause:
            if seen[-p] == i:
                break
            if seen[p] != i:
                seen[p] = i
                row.append(p)
        else:
            out.append(row)
    return Formula(f.variables, out)


def binary_interior(f: Formula) -> list[bool]:
    """Greedy maximal set leaving at most two interior literals per clause."""
    by_var = [[] for _ in range(f.variables + 1)]
    for i, c in enumerate(f.clauses):
        for p in c:
            by_var[abs(p)].append(i)
    used = [0] * len(f.clauses)
    interior = [False] * len(by_var)
    for x in range(1, len(by_var)):
        if all(used[i] < 2 for i in by_var[x]):
            interior[x] = True
            for i in by_var[x]:
                used[i] += 1
    return interior


def matching_interior(f: Formula) -> tuple[list[bool], list[int]]:
    """Disjoint positive demands, negative cliques and guarded unary bans."""
    k = f.variables
    pos = [0] * (k + 1)
    graph = [[] for _ in pos]
    for c in f.clauses:
        for p in c:
            if p > 0:
                pos[p] += 1
        if len(c) == 2 and max(c) < 0:
            a, b = -c[0], -c[1]
            graph[a].append(b)
            graph[b].append(a)
    allowed = [i > 0 and n <= 1 for i, n in enumerate(pos)]
    # Retain entire clique components only. Ignore parallel negative clauses.
    color = [0] * (k + 1)
    mark = [0] * (k + 1)
    for start in range(1, k + 1):
        if color[start] or not allowed[start]:
            continue
        color[start] = start
        group = [start]
        edges = 0
        for x in group:
            for y in graph[x]:
                if not allowed[y] or mark[y] == x:
                    continue
                mark[y] = x
                edges += 1
                if not color[y]:
                    color[y] = start
                    group.append(y)
        if edges // len(group) != len(group) - 1 or edges % len(group):
            for x in group:
                allowed[x] = False
    # A remaining negative interior literal outside a binary exclusion
    # must be the only interior literal in its clause.
    for c in f.clauses:
        row = [p for p in c if allowed[abs(p)]]
        if len(row) >= 2 and min(row) < 0 and not (len(c) == 2 and max(c) < 0):
            for p in row:
                allowed[abs(p)] = False
    return allowed, color


def match(demands: list[list[int]], colors: int) -> bool:
    """Augment increasingly long prefixes of the demand list."""
    slot = [0] * len(demands)
    owner = [-1] * (colors + 1)
    parent = [-1] * (colors + 1)
    stamp = [-1] * (colors + 1)
    for start in range(len(demands)):
        queue = [start]
        end = 0
        for d in queue:
            for color in demands[d]:
                if stamp[color] == start:
                    continue
                stamp[color] = start
                parent[color] = d
                if owner[color] < 0:
                    end = color
                    break
                queue.append(owner[color])
            if end:
                break
        if not end:
            return False
        while end:
            d = parent[end]
            owner[end] = d
            slot[d], end = end, slot[d]
    return True


def two_sat(k: int, variables: list[int], neighbors) -> list[int] | None:
    """Iterative Kosaraju. A signed index p addresses the literal p."""
    vertices = [p for x in variables for p in (-x, x)]
    seen = [False] * (2 * k + 1)
    finish = []
    for p in vertices:
        if seen[p]:
            continue
        seen[p] = True
        stack = [(p, neighbors(p))]
        while stack:
            v, edges = stack[-1]
            q = next(edges, None)
            if q is None:
                finish.append(v)
                stack.pop()
            elif not seen[q]:
                seen[q] = True
                stack.append((q, neighbors(q)))
    comp = [0] * len(seen)
    for i, p in enumerate(reversed(finish), 1):
        if comp[p]:
            continue
        comp[p] = i
        todo = [p]
        while todo:
            # Implication edges occur in contrapositive pairs.
            for q in neighbors(-todo.pop()):
                if not comp[-q]:
                    comp[-q] = i
                    todo.append(-q)
    if any(comp[x] == comp[-x] for x in variables):
        return None
    return [x if comp[x] > comp[-x] else -x for x in variables]


class Projection:
    def __init__(self, f: Formula, matching=True, replay=False, guards=None):
        f = normalize(f)
        self.k = f.variables
        inside = binary_interior(f)
        self.colors = None
        if guards is not None:
            # Explicit split for experiments. The residual must be binary.
            inside = [i != 0 for i in range(self.k + 1)]
            for x in guards:
                if not 1 <= x <= self.k:
                    raise ValueError("unknown guard")
                inside[x] = False
        elif matching:
            other, colors = matching_interior(f)
            if sum(other) > sum(inside):
                inside, self.colors = other, colors
        self.x = [i for i in range(1, self.k + 1) if not inside[i]]
        self.y = [i for i in range(1, self.k + 1) if inside[i]]
        self.rows = [([p for p in c if not inside[abs(p)]],
                      [p for p in c if inside[abs(p)]]) for c in f.clauses]
        if self.colors is None and any(len(row) > 2 for _, row in self.rows):
            raise ValueError("interior exceeds 2-CNF")
        self.limit = 0 if replay else 1 + self.k + sum(map(len, f.clauses))
        self.stats = Stats(len(self.x), self.colors is not None)
        self.path = []

    def feasible(self, pins: list[int]) -> bool:
        """Only rows with every guard literal already false are active."""
        self.stats.tests += 1
        assigned = [False] * (2 * self.k + 1)
        for p in self.path:
            assigned[p] = True
        for p in pins:
            assigned[p] = True
        if self.colors is None:
            edges = [[] for _ in assigned]
            for guard, row in self.rows:
                if all(assigned[-p] for p in guard):
                    if not row:
                        return False
                    edges[-row[0]].append(row[-1])
                    if len(row) == 2:
                        edges[-row[1]].append(row[0])
            return two_sat(self.k, self.y, lambda p: iter(edges[p])) is not None
        bans = [False] * (self.k + 1)
        demands = []
        for guard, row in self.rows:
            if all(assigned[-p] for p in guard):
                if not row:
                    return False
                if row[0] > 0:
                    demands.append(row)
                elif len(row) == 1:
                    bans[-row[0]] = True
                # Negative pairs are already enforced by the colors.
        return match([[self.colors[p] for p in row if not bans[p]] for row in demands], self.k)

    def trial(self, free, ids, high):
        """Decide or return an inverted pair or a forced-neutral split."""
        self.stats.trials += 1
        top = [False] * (2 * self.k + 1)
        for b in high:
            top[b] = True
        defaults = [x if top[ids[x]] else -x for x in free if ids[x]]
        neutral = [x for x in free if not ids[x]]
        forced = []
        rest = defaults
        while True:
            if not self.feasible(forced):
                return "unsat", 0, 0
            todo = []
            for p in rest:
                if self.feasible(forced + [p]):
                    todo.append(p)
                else:
                    forced.append(-p)
            if len(todo) == len(rest):
                break
            rest = todo

        def edges(p):
            for x in neutral:
                for q in (-x, x):
                    if p != q and not self.feasible(forced + ([p] if p == -q else [p, -q])):
                        yield q

        binary = two_sat(self.k, neutral, edges)
        if binary is None:
            return "unsat", 0, 0
        picked = [0] * (self.k + 1)
        for p in forced + rest + binary:
            picked[abs(p)] = p
        bad = [picked[x] for x in free]
        if self.feasible(bad):
            return "sat", 0, 0
        for i in range(len(bad) - 1, -1, -1):
            test = bad[:i] + bad[i + 1:]
            if not self.feasible(test):
                bad = test
        blocks = [ids[p] if p > 0 else -ids[-p] for p in bad]
        positive = [b for b in blocks if top[b]]
        half = [abs(p) for p, b in zip(bad, blocks) if not b]
        if not positive:
            assert len(half) >= 3
            return "split", half[0], 0
        a = positive[0]
        assert len(positive) > 1 or half
        return "swap", a, positive[1] if len(positive) > 1 else a

    def cycle(self, start, free, ids, history):
        """Find a directed cycle in the transcript by deleting sources."""
        def transcript():
            if history is not None:
                yield from history
                return
            self.stats.replays += 1
            high = start.copy()
            for _ in range(len(high) * 2):
                for _ in range(len(high)):
                    kind, a, b = self.trial(free, ids, high)
                    assert kind == "swap"
                    yield a, b
                    swap(high, a, b)

        live = [False] * (2 * self.k + 1)
        vertices = [v for b in start for v in (b, -b)]
        for v in vertices:
            live[v] = True
        while vertices:
            parent = [0] * len(live)
            for a, b in transcript():
                if live[a] and live[-b]:
                    parent[-b] = a
                if live[b] and live[-a]:
                    parent[-a] = b
            remain = [v for v in vertices if parent[v]]
            if len(remain) == len(vertices):
                v = remain[0]
                while live[v]:
                    live[v] = False
                    v = parent[v]
                found = [v]
                while parent[found[-1]] != v:
                    found.append(parent[found[-1]])
                return found
            for v in vertices:
                live[v] = bool(parent[v])
            vertices = remain
        return []

    def phase(self):
        pinned = [False] * (self.k + 1)
        for p in self.path:
            pinned[abs(p)] = True
        free = [x for x in self.x if not pinned[x]]
        ids = list(range(self.k + 1))
        while True:
            start = [-x for x in free if abs(ids[x]) == x]
            high = start.copy()
            if not high:
                return self.trial(free, ids, high)[:2]
            history = []
            found = []
            # 2h² exceeds the maximum inversions of 2h distinct blocks.
            for _ in range(len(high) * 2):
                for _ in range(len(high)):
                    kind, a, b = self.trial(free, ids, high)
                    if kind != "swap":
                        return kind, a
                    swap(high, a, b)
                    if len(history) < self.limit:
                        history.append((a, b))
                        h = len(history)
                        if not (h & (h - 1)):
                            found = self.cycle(start, free, ids, history)
                            if found:
                                break
                if found:
                    break
            if not found:
                found = self.cycle(start, free, ids, None)
            assert found
            self.stats.merges += 1
            cycle = [False] * (2 * self.k + 1)
            for v in found:
                cycle[v] = True
            rep = 0 if any(cycle[-v] for v in found) else found[0]
            for x in free:
                if cycle[ids[x]]:
                    ids[x] = rep
                elif cycle[-ids[x]]:
                    ids[x] = -rep

    def decide(self) -> bool:
        stats = self.stats
        while True:
            stats.nodes += 1
            stats.depth = max(stats.depth, len(self.path))
            kind, x = self.phase()
            if kind == "sat":
                self.path.clear()
                return True
            if kind == "split":
                stats.splits += 1
                self.path.append(-x)
                continue
            assert kind == "unsat"
            while self.path and self.path[-1] > 0:
                self.path.pop()
            if not self.path:
                return False
            self.path[-1] *= -1


def swap(high, a, b):
    """Exchange a with −b and b with −a simultaneously, once if a=b."""
    i, j = high.index(a), high.index(b)
    high[i], high[j] = -b, -a


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stats", action="store_true")
    cli.add_argument("--no-matching", action="store_true")
    cli.add_argument("--replay", action="store_true")
    args = cli.parse_args()
    try:
        instance = Projection(parse(sys.stdin.buffer.read()), not args.no_matching, args.replay)
    except ValueError as e:
        cli.error(str(e))
    sat = instance.decide()
    if args.stats:
        print(json.dumps({"sat": sat, **asdict(instance.stats)}, sort_keys=True))
    else:
        print("SAT" if sat else "UNSAT")


if __name__ == "__main__":
    main()
