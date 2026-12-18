"""Finite complete checks of the incidence projection and guarded variants."""
from functools import cache
from itertools import product, combinations
import argparse
import random

from .projection import Graph, fixed, guarded, constant_one

SEED = 248575


@cache
def independent(d):
    out = []
    for mask in range(1 << (1 << d)):
        rows = [i for i in range(1 << d) if mask >> i & 1]
        if all((a ^ b).bit_count() > 1 for a, b in combinations(rows, 2)):
            out.append(tuple(rows))
    return out


def lookup(g):
    """Independent truth columns indexed by global edge assignments."""
    ans = []
    for edges in g.inc:
        forbid = [0] * (1 << len(edges))
        for a in range(1 << len(g.edges)):
            row = sum(((a >> e) & 1) << i for i, e in enumerate(edges))
            forbid[row] |= 1 << a
        good = {}
        for rows in independent(len(edges)):
            good[rows] = ((1 << (1 << len(g.edges))) - 1) ^ sum(forbid[r] for r in rows)
        ans.append(good)
    return ans


def topologies():
    p3 = [(0, 1), (1, 2)]
    c3 = p3 + [(2, 0)]
    p4 = p3 + [(2, 3)]
    c4 = p4 + [(3, 0)]
    yield "edge", [(0, 1)]
    yield "path3", p3
    yield "triangle", c3
    yield "path4", p4
    yield "star", [(0, 1), (0, 2), (0, 3)]
    yield "cycle4", c4
    yield "paw", c3 + [(0, 3)]
    yield "diamond", c4 + [(0, 2)]
    yield "complete4", list(combinations(range(4), 2))
    yield "parallel", [(0, 1)]*2
    yield "two_parallel_blocks", p3*2


def exhaustive(quick):
    total = 0
    for name, edges in topologies():
        g = Graph(max(max(e) for e in edges)+1, edges)
        columns = lookup(g)
        counts = [0, 0]
        for rows in product(*columns):
            mask = -1
            for table, row in zip(columns, rows):
                mask &= table[row]
            assert fixed(g, rows) == bool(mask), (name, rows)
            counts[bool(mask)] += 1
            if quick and sum(counts) == 256:
                break
        print(name, counts[1], counts[0], flush=True)
        total += sum(counts)
    return total


def slices(quick):
    counts = [0, 0]
    for edges in ([(0,1)], [(0,1)]*2, [(0,1),(1,2),(2,0)]):
        g = Graph(max(max(e) for e in edges)+1, edges)
        columns = lookup(g)
        profiles = [list(product(table, repeat=2)) for table in columns]
        for j, pair in enumerate(product(*profiles)):
            m0, m1 = -1, -1
            rules = []
            for table, (zero, one) in zip(columns, pair):
                m0 &= table[zero]
                m1 &= table[one]
                rules.append([(r, () if r in zero and r in one else ((1,) if r in one else (-1,)))
                              for r in sorted(set(zero) | set(one))])
            assert guarded(g, rules) == bool(m0 | m1), rules
            counts[bool(m0 | m1)] += 1
            if quick and j == 255:
                break
    print("one_parameter", counts[1], counts[0], flush=True)
    return sum(counts)


def xor_test(quick):
    counts = [0, 0]
    rng = random.Random(SEED)

    def one(k, cubes):
        expected = True
        for bits in product((False, True), repeat=k):
            parity = sum(all(bits[abs(l)-1] == (l > 0) for l in c) for c in cubes) & 1
            if not parity:
                expected = False
                break
        assert constant_one(cubes) == expected
        counts[expected] += 1

    terms = [[s*(i+1) for i, s in enumerate(row) if s] for row in product((-1, 0, 1), repeat=2)]
    for mask in range(1 << len(terms)):
        one(2, [c for i, c in enumerate(terms) if mask >> i & 1])
    for _ in range(100 if quick else 5000):
        k = rng.randint(1, 7)
        cubes = []
        for _ in range(rng.randint(0, 25)):
            c = [i*rng.choice((-1, 1)) for i in range(1, k+1) if rng.randrange(2)]
            if c and rng.randrange(10) == 0:
                c.append(-c[0])
            cubes.append(c)
        one(k, cubes)
    print("XOR_constant_one", counts[1], counts[0], flush=True)
    k = 24 if quick else 300
    partition = [[-j for j in range(1, i)] + [i] for i in range(1, k+1)]
    rest = [-j for j in range(1, k+1)]
    assert not constant_one(partition)
    assert constant_one(partition + [rest])
    # One active guard per valuation, even though full expansion would
    # require a monomial for every subset of the variables in rest.
    g = Graph(2, [(0,1)])
    assert not guarded(g, [[(0, c) for c in partition+[rest]], [(1, [])]])
    assert guarded(g, [[(0, c) for c in partition], [(1, [])]])
    print("guard_partition", k, "PASS")
    return sum(counts)


def rejects():
    for edges in ([(0,0)], [(0,2)], []):
        try:
            Graph(2, edges)
        except ValueError:
            continue
        raise AssertionError(edges)
    g = Graph(2, [(0,1)])
    for inp in ([[0,1],[]], [[0,0],[]], [[2],[]]):
        try:
            fixed(g, inp)
        except ValueError:
            continue
        raise AssertionError(inp)
    for inp in ([[(0,[1]),(1,[1])],[]], [[(0,[]),(0,[1])],[]], [[(0,[1,-1])],[]]):
        try:
            guarded(g, inp)
        except ValueError:
            continue
        raise AssertionError(inp)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true")
    quick = parser.parse_args().quick
    print("seed", SEED, "quick", quick)
    print("domain true false")
    total = slices(quick) + xor_test(quick) + exhaustive(quick)
    rejects()
    # A long path exercises the nonrecursive DFS and incidence traversal.
    n = 1000 if quick else 100000
    g = Graph(n, [(i,i+1) for i in range(n-1)])
    rows = [[1]] + [[1,2]]*(n-2) + [[1]]
    assert fixed(g, rows)
    rows[-1] = [0]
    assert not fixed(g, rows)
    print("path", n, "both outcomes")
    print("total small cases", total)
    print("PASS")


if __name__ == "__main__":
    main()
