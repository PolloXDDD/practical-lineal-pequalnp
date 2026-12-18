"""Structural counts, independent of timer and machine."""
import csv
import hashlib
import sys

from .families import dimacs, frontier, mixed, parity
from .solver import solve, parse
from .verify import verify


def cases():
    for h in [3, 6, 9, 12, 15]:
        for sat in [False, True]:
            yield "tree", h, frontier(h, sat), sat
    for d in [3, 10, 100, 1000, 10000]:
        for sat in [False, True]:
            yield "mixed", d, mixed(d, sat), sat
    for d in [2, 4, 6, 8, 10, 12]:
        for sat in [False, True]:
            yield "parity", d, parity(d, sat), sat


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    o = csv.writer(sys.stdout, lineterminator="\n")
    o.writerow("family parameter bytes clauses names decision projected guards trials leaves resolutions peak_stack max_width expanded_literals verifier_visits sha256".split())
    for family, d, rows, expected in cases():
        data = dimacs(rows)
        f = parse(data)
        a = solve(f)
        cost = verify(f, a.model, a.proof)
        assert (a.model is not None) == expected
        if family == "parity":
            assert a.guards == d
            assert a.trials == (1 if expected else 2**d)
        else:
            assert a.guards == 0 and a.trials == 1
            assert cost.leaves <= 4 * len(rows) and cost.peak <= 4
        if family == "tree" and not expected:
            assert cost.leaves == len(rows) and cost.width == 2**(d-1)
        o.writerow((family, d, len(data), len(rows), f.variables, "SAT" if expected else "UNSAT",
                    a.projected, a.guards, a.trials, cost.leaves, cost.resolutions, cost.peak,
                    cost.width, cost.symbols, cost.visits, hashlib.sha256(data).hexdigest()))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
