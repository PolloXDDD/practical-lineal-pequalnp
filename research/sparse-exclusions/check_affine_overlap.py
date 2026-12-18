"""Differential and degree-four raw controls for short affine row overlap."""
from collections import Counter
from itertools import product
from random import Random

from affine_components import project_low_degree
from affine_core import factor_equations, solve_affine
from affine_overlap import overlap_reduce
from dimacs_core import normalize, print_dimacs
from leaf_core import leaf_core, profile, two_sat_core


def holds(values, rows):
    return all(sum(values[v] for v in row) % 2 == b for row, b in rows)


def check_small():
    rng = Random(2026121823)
    n = 6
    for k in range(4096):
        planted = [rng.randrange(2) for _ in range(n)]
        rows = []
        for _ in range(rng.randrange(1, 20)):
            scope = set(rng.sample(range(n), rng.randrange(n + 1)))
            rhs = sum(planted[v] for v in scope) % 2 if k % 2 else rng.randrange(2)
            rows.append((scope, rhs))
        reduced, labels = overlap_reduce(rows, Counter())
        for values in product((0, 1), repeat=n):
            conforms = all(values[v] == (0 if root is None else values[root]) ^ offset
                           for v, (root, offset) in labels.items() if v is not None)
            assert holds(values, rows) == (conforms and holds(values, reduced))
    print("4096 seeded systems; 262144 assignment equivalences")


def ring(n, offsets, flip, seed):
    clauses = [[(v, neg) for v, neg in zip(tuple((i+d) % n for d in offsets), bits)]
               for i in range(n) for bits in product((0, 1), repeat=4)
               if sum(bits) % 2 != int(flip and i == 0)]
    rng = Random(seed)
    names = [str(i+1).encode() for i in range(n)]
    rng.shuffle(names)
    rng.shuffle(clauses)
    for c in clauses:
        rng.shuffle(c)
    return print_dimacs(names, clauses, comments=False)


def check_rings():
    print("n flipped bytes signatures differences anchor_entries residual_rows")
    for n in (17, 64, 257, 1024):
        for flip in (False, True):
            for seed in (55, 89):
                raw = ring(n, (0, 1, 2, 3), flip, seed)
                width, full = normalize(raw)
                factors, _ = leaf_core(width, full)
                assert profile(factors) == profile(full)
                assert two_sat_core(width, factors) is None
                rows = list(factor_equations(factors))
                assert len(rows) == n
                assert Counter(v for s, _ in rows for v in s) == dict.fromkeys(range(n), 4)
                pre = Counter()
                unchanged = list(project_low_degree(rows, pre))
                assert pre["graph_edges"] == 0 and len(unchanged) == n
                meter = Counter()
                reduced, _ = overlap_reduce(rows, meter)
                assert meter["tree_differences"] == n-1
                assert meter["anchor_entries"] == 4
                vars_left = sorted({v for scope, _ in reduced for v in scope})
                assert len(vars_left) <= 4
                result = any(holds(dict(zip(vars_left, bits)), reduced)
                             for bits in product((0, 1), repeat=len(vars_left)))
                assert result == solve_affine(factors, project=True) == (not flip)
                if seed == 55:
                    print(n, flip, len(raw), meter["signatures"],
                          meter["tree_differences"], meter["anchor_entries"], len(reduced))

    # Distinct nonzero differences among offsets imply overlaps of at most one.
    _, factors = normalize(ring(257, (0, 1, 4, 10), False, 55))
    rows = list(factor_equations(factors))
    meter = Counter()
    reduced, labels = overlap_reduce(rows, meter)
    assert reduced == rows and labels == {None: (None, 0)}
    assert meter["tree_differences"] == 0
    print("257 degree-four no-overlap rows are unchanged")


if __name__ == "__main__":
    check_small()
    check_rings()
