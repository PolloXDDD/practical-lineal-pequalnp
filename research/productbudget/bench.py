"""Deterministic scalar counts, including all direct-answer setup."""
import csv
import sys

from ..word.format import encode
from .check import charge
from .family import exclusion, groups, instance
from .program import execute
from .solver import fast


def benchmark():
    for g in range(1, 9):
        for drop in (None, 0):
            yield g, 4**g-int(drop is not None), encode(instance(g, drop)), drop is not None
    for g in (32, 1024, 10000, 100000):
        row = exclusion([0]*g)
        yield g, 2, encode([*groups(g), row, row]), True


def main():
    csvout = csv.writer(sys.stdout, lineterminator="\n")
    csvout.writerow(["groups", "exclusions", "bytes", "decision", "steps", "budget", "slack", "work_cells"])
    for g, t, data, sat in benchmark():
        result = execute(data)
        assert result.direct and result.answer == sat and fast(data) == sat
        n = len(data)
        assert result.steps == charge(g, t, sat, n)
        csvout.writerow([g, t, n, "SAT" if sat else "UNSAT", result.steps, 2*n+10,
                         2*n+10-result.steps, result.work])


if __name__ == "__main__":
    main()
