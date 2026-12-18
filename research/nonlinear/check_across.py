"""Cross-check guarded composition and the degree-four tree reduction."""
import itertools
import random

from .projection import Graph, across, fixed, guarded, _validate
from .reduction import reduce_three

SEED = 74673


def value(bit, y):
    return bool(y & (1 << (abs(bit)-1))) == (bit > 0)


def active(tables, y):
    return [[row for row, guard in t if all(value(l, y) for l in guard)] for t in tables]


def brute(graph, tables, k):
    for y in range(1 << k):
        bad = active(tables, y)
        for a in range(1 << len(graph.edges)):
            valid = True
            for v, incident in enumerate(graph.inc):
                row = sum(((a >> e) & 1) << i for i, e in enumerate(incident))
                if row in bad[v]:
                    valid = False
                    break
            if valid:
                return True
    return False


def samples(rng):
    edge = [(0, 1)]
    path = edge + [(1, 2)]
    triangle = path + [(2, 0)]
    tree = [(0, 1), (1, 2), (1, 3)]
    for edges in (edge, edge*2, path, path*2, triangle, tree, tree*2,
                  tree + [(2, 4), (2, 5)], triangle + [(2, 3), (3, 4), (4, 2)]):
        counts = [0, 0]
        for trial in range(200):
            n = max(max(e) for e in edges)+1
            names = rng.sample(range(n), n)
            g = Graph(n, [(names[a], names[b]) for a, b in edges])
            k = rng.randrange(1, 4)
            tables = [[] for _ in range(n)]
            for y in range(1 << k):
                guard = tuple((i+1) if y >> i & 1 else -(i+1) for i in range(k))
                # Force an obstruction in one third of the trials. Choose
                # incidence labels obeying all block XOR conditions.
                labels = {}
                for b in range(n, len(g.tree)):
                    parity = (len(g.tree[b])-1) & 1
                    for v in g.tree[b][:-1]:
                        labels[v, b] = rng.randrange(2)
                        parity ^= labels[v, b]
                    labels[g.tree[b][-1], b] = parity
                for v in range(n):
                    d = len(g.inc[v])
                    forbidden = set()
                    if trial % 3 == 0:
                        for x in range(1 << d):
                            if all(sum((x >> i) & 1 for i, e in enumerate(g.inc[v])
                                       if g.owner[e] == b) % 2 == labels[v, b] for b in g.tree[v]):
                                forbidden.add(x)
                    for x in rng.sample(range(1 << d), 1 << d):
                        if trial % 3 == 2 and rng.randrange(3):
                            continue
                        if all((x ^ a).bit_count() != 1 for a in forbidden):
                            forbidden.add(x)
                    tables[v].extend((x, guard) for x in sorted(forbidden))
            target = brute(g, tables, k)
            assert across(g, tables) == target, (edges, trial)
            if len(g.blocks) == 1:
                assert guarded(g, tables) == target
            counts[target] += 1
        print("edges", edges, "SAT", counts[1], "UNSAT", counts[0])


def reduction_checks(rng):
    cases = 0
    amounts = [0, 0]
    # All nonempty subsets of the eight distinct full-width 3-clauses,
    # plus repeated literals and clauses on a sparse set of names.
    clauses = list(itertools.product(*( (i, -i) for i in (1,2,3) )))
    rows = [[c for i, c in enumerate(clauses) if mask >> i & 1] for mask in range(1,256)]
    rows.extend([[tuple(rng.choice((-3,-2,-1,1,2,3)) for _ in range(3))
                  for _ in range(rng.randrange(1, 7))] for _ in range(60)])
    rows.append([(1,1,1), (-1,-1,-1)])
    for f in rows:
        g, tab = reduce_three(f)
        assert g.n == 1+len(g.edges) and max(map(len, g.inc)) <= 4
        assert all(len(x) == 1 for t in _validate(g, tab) for x in t.values())
        for y in range(8):
            target = all(any(value(l, y) for l in c) for c in f)
            assert fixed(g, active(tab,y)) == target
            amounts[target] += 1
            cases += 1
    print("degree4", len(rows), "CNFs", cases, "slices", amounts[1], amounts[0])


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    rng = random.Random(SEED)
    print("seed", SEED)
    samples(rng)
    reduction_checks(rng)
    print("PASS")


if __name__ == "__main__":
    main()
