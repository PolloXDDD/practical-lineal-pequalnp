"""Raw scrambling, witness, parity counterexample, and recognition rejection."""
from collections import Counter
from itertools import product
from random import Random

from affine_core import factor_equations, solve_affine
from affine_cycle import OFFSETS, recover, seed, witness
from dimacs_core import decide, normalize, print_dimacs
from leaf_core import leaf_core


def image(values):
    n = len(values)
    return [sum(values[(i+d) % n] for d in OFFSETS) & 1 for i in range(n)]


def raw_cycle(bits, rng, near_miss=False):
    n = len(bits)
    clauses = []
    for i, b in enumerate(bits):
        scope = [(i+d) % n for d in OFFSETS]
        if near_miss and i == 0:
            scope[-1] = 11
        for assignment in product((0, 1), repeat=4):
            if sum(assignment) % 2 != b:
                clause = list(zip(scope, assignment))
                rng.shuffle(clause)
                clauses.append(clause)
    ids = [str(i+1).encode() for i in range(n)]
    rng.shuffle(ids)
    rng.shuffle(clauses)
    return print_dimacs(ids, clauses, comments=False)


def check():
    rng = Random(202612182330)
    for n in (11, 12, 13):
        images = {tuple(image(v)) for v in product((0, 1), repeat=n)}
        for k in range(64):
            b = image([rng.randrange(2) for _ in range(n)]) if k % 2 else [
                rng.randrange(2) for _ in range(n)]
            assert (seed(b, Counter()) is not None) == (tuple(b) in images)
    print("192 ordered RHS cases against exhaustive images")
    for n in (31, 32, 63, 257, 1031):
        for case in ("zero", "one", "two", "planted"):
            b = [0]*n
            if case in ("one", "two"):
                b[0] = 1
                b[1] = int(case == "two")
            elif case == "planted":
                b = image([rng.randrange(2) for _ in range(n)])
            raw = raw_cycle(b, rng)
            widths, factors = normalize(raw)
            factors, _ = leaf_core(widths, factors)
            rows = list(factor_equations(factors))
            meter = Counter()
            order, rhs = recover(rows, meter)
            solution = seed(rhs, meter)
            outcome = solution is not None
            assert outcome == solve_affine(factors) == decide(raw)
            assert meter["edge_tags"] == 12*n and meter["recurrence_steps"] == n
            if n in (31, 257):
                assert meter["wrap_rank"] == (4 if n == 31 else 9)
            if case == "two" and n in (31, 257):
                assert outcome == (n == 257)
            if case in ("zero", "planted"):
                assert outcome
            if case == "one":
                assert not outcome
            if solution is not None:
                x = witness(order, rhs, solution)
                assert all(sum(x[v] for v in scope) % 2 == b0 for scope, b0 in rows)
            if case == "two":
                print(n, len(raw), "two flips:", "SAT" if outcome else "UNSAT",
                      "wrap rank", meter["wrap_rank"])
        _, factors = normalize(raw_cycle([0]*n, rng, near_miss=True))
        assert recover(list(factor_equations(factors)), Counter()) is None
    print("20 scrambled DIMACS cases, 5 edited-pattern rejections")


if __name__ == "__main__":
    check()
