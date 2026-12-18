"""Exhaustively check projection, then exercise degree-three graphs via DIMACS."""
from collections import Counter
from itertools import product
from random import Random

from affine_components import project_low_degree
from affine_core import solve_affine
from dimacs_core import decide, normalize, print_dimacs
from leaf_core import leaf_core, profile, two_sat_core


def satisfies(values, equations):
    return all(sum(values[v] for v in row) % 2 == rhs for row, rhs in equations)


def check_small():
    vectors = tuple(product((0, 1), repeat=3))
    checked = 0
    for matrix in product(vectors, repeat=3):
        scopes = [{v for v, a in enumerate(row) if a} for row in matrix]
        live = [v for v, col in enumerate(zip(*matrix)) if sum(col) > 2]
        for bits in vectors:
            original = list(zip(scopes, bits))
            reduced = list(project_low_degree(original, Counter()))
            assert all(row <= set(live) for row, _ in reduced)
            for values in product((0, 1), repeat=len(live)):
                assignment = dict(zip(live, values))
                expected = any(satisfies(a, original) for a in vectors
                               if all(a[i] == v for i, v in assignment.items()))
                assert satisfies(assignment, reduced) == expected
                checked += 1
    assert checked == 5832
    print(f"{checked} exhaustive retained assignments match brute force")


def raw_prism(m, flip, seed):
    # Two cycles plus a perfect matching: 2m vertices, 3m edges.
    edges = [(layer*m+i, layer*m+(i+1) % m) for layer in (0, 1) for i in range(m)]
    edges += [(i, m+i) for i in range(m)]
    scopes = [[] for _ in range(2*m)]
    for eid, (u, v) in enumerate(edges):
        scopes[u].append(eid)
        scopes[v].append(eid)
    clauses = [list(zip(scope, a)) for i, scope in enumerate(scopes)
               for a in product((0, 1), repeat=3) if sum(a) % 2 != (flip and i == 0)]
    rng = Random(seed)
    rng.shuffle(clauses)
    names = [str(i+1).encode() for i in range(3*m)]
    rng.shuffle(names)
    for c in clauses:
        rng.shuffle(c)
    return print_dimacs(names, clauses, comments=False)


def check_graphs():
    print("m flipped input_entries prepass_graph_edges residual_xors baseline_xors")
    for m in (3, 32, 256, 1024):
        for flip in (False, True):
            for seed in (17, 29):
                raw = raw_prism(m, flip, seed)
                width, normalized = normalize(raw)
                core, _ = leaf_core(width, normalized)
                assert profile(core) == profile(normalized)
                assert two_sat_core(width, core) is None
                pre, old = Counter(), Counter()
                assert solve_affine(core, old) == (not flip)
                assert solve_affine(core, pre, project=True) == (not flip)
                assert decide(raw) == (not flip)
                assert pre["input_entries"] == pre["aggregation_visits"] == 6*m
                assert pre["graph_edges"] == 3*m
                assert pre["xors"] == pre["output_entries"] == 0
                assert pre["equations"] == flip
                if seed == 17:
                    print(m, flip, pre["input_entries"], pre["graph_edges"],
                          pre["xors"], old["xors"])


def check_partial():
    both_zero = [((0,), [(1,)]), ((1,), [(1,)])]
    unequal = ((0, 1), [(0, 0), (1, 1)])
    nonaffine = ((0, 1, 2), [(0, 0, 0)])
    for project in (False, True):
        assert solve_affine(both_zero + [nonaffine], project=project) is None
        assert solve_affine(both_zero + [unequal, nonaffine], project=project) is False


if __name__ == "__main__":
    check_partial()
    check_small()
    check_graphs()
