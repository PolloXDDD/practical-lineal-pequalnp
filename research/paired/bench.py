"""Exact program cost on paired-grid examples and structured near misses."""
import csv
import hashlib
import sys

from ..word.format import encode
from .check import charge
from .family import ring, grid
from .program import execute
from .solver import solve


def cases():
    for side in (2, 3, 5, 10, 32, 100, 256):
        for sat in (True, False):
            yield "grid", side, list(grid(side, sat)), sat
    for j in (31, 61, 62, 511, 4096, 32768, 262144):
        for sat in (True, False):
            yield "long-param", j, list(ring([(1 << j, i & 1, (i & 1) ^ (i == 1 and not sat))
                                               for i in range(3)])), sat
    for side in (2, 3):
        for sat in (True, False):
            clauses = list(grid(side, sat))
            clauses[-2:] = reversed(clauses[-2:])
            yield "reordered", side, clauses, sat


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("family", "parameter", "result", "bytes", "steps", "budget", "work_words",
                  "nodes", "sha256"))
    for family, n, f, sat in cases():
        data = encode(f)
        r = execute(data)
        assert r.answer == sat == solve(data)
        assert r.direct == (family != "reordered")
        if r.direct:
            assert r.steps == charge(f)
        out.writerow((family, n, "SAT" if sat else "UNSAT", len(data), r.steps,
                      2*len(data)+10, r.work, r.nodes, hashlib.sha256(data).hexdigest()))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
