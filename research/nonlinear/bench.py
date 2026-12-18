"""Deterministic machine counts, including detection, all reads and sorting."""
import csv
from hashlib import sha256
import sys

from .family import binary
from .solver import ring
from .vm import execute


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("gates", "result", "bytes", "steps", "budget", "recognition",
                  "sort", "check_and_return", "work_words", "sha256"))
    for g in (2, 4, 6, 10, 100, 1000, 4094, 4096, 4098, 10000, 32768):
        for sat in (False, True):
            data = binary(g, sat, seed=327947)
            run = execute(data)
            assert run.direct and run.answer == sat == ring(data)
            read, order = sum(run.hits[255:553]), sum(run.hits[553:653])
            out.writerow((g, "SAT" if sat else "UNSAT", len(data), run.steps, 2*len(data)+10,
                          read, order, run.steps-read-order, run.work, sha256(data).hexdigest()))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
