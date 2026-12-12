"""Reproducible scalability ledger. Counts machine instructions, not host time."""
import csv
import hashlib
import sys

from .check import delayed
from .format import encode
from .solver import solve
from .vm import execute


def cases():
    yield "empty", 0, [], True
    yield "empty-clause", 0, [[]], False
    yield "renamed", 0, [[6], [-6]], False
    yield "mixed", 0, [[5], [-6]], True
    yield "late-renamed", 0, [[7], [-7]], False
    yield "late-mixed", 0, [[6], [-7]], True
    for k in (10, 100, 1000, 10000, 100000, 1000000):
        yield "many-positive", k, [range(1, k + 1)], True
        yield "late-conflict", k, [range(1, k + 1), [2], [-2]], False
    for k in (10, 100, 1000, 10000, 100000):
        yield "chain", k, [[1], *[[-i, i + 1] for i in range(1, k)]], True
        yield "chain-core", k, [[1], *[[-i, i + 1] for i in range(1, k)], [-4]], False
    for d in (1, 2, 4, 6, 8, 10, 12, 14):
        for sat in [True, False]:
            yield "delayed", d, delayed(d, sat), sat
    for bits in (31, 64, 1024, 16384, 262144):
        x = 1 << bits
        yield "long-sat", bits, [[x], [-3]], True
        yield "long-contradiction", bits, [[x], [-x]], False


def main(run=execute, decide=solve):
    if not __debug__:
        raise RuntimeError("enable assertions")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("family", "parameter", "bytes", "result", "steps", "budget", "steps_over_budget",
                  "work_words", "search_nodes", "sha256"))
    for family, param, f, expected in cases():
        data = encode(f)
        result = run(data)
        assert result.answer == expected == decide(data)
        budget = 2 * len(data) + 10
        out.writerow((family, param, len(data), "SAT" if expected else "UNSAT",
                      result.steps, budget, result.steps - budget, result.work,
                      result.nodes, hashlib.sha256(data).hexdigest()))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
