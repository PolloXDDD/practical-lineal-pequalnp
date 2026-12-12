"""Run the complete packed + scalar instruction trace on valid files."""
import argparse
import csv
from hashlib import sha256
import sys

from reference.families import deep, encode
from research.challenge.check import emit
from .check import audit, difficult
from .machine import CODE, LABELS, PREFIX, execute


def cases():
    yield "empty", 0, b"p cnf 0 0"
    yield "empty_clause", 0, b"p cnf 0 1\n0"
    forced = encode(5, [[-4], [5] * 151])
    for raw in (forced[:-1], forced):
        yield "last_group", len(raw), raw
    for n in (318, 319, 374, 375, 4188, 100_000):
        k, e = divmod(n - 21, 2)
        yield "compact", n, emit(e, [b"1"] * (k+1))
        yield "compact", n, emit(e, [b"2"] + [b"1"] * k)
    for k in (6, 8, 10, 12):
        for answer in (False, True):
            yield "fallback", k, difficult(k, answer)
    for k in (100, 1000, 10_000):
        yield "deep", k, deep(k)
        yield "mixed", k, encode(k, [[i, -1] for i in range(2, k+1)] + [[1]])
        yield "core", k, encode(k, [[-i, 1] for i in range(2, k+1)] + [[-1], [1]])


def measure(records):
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("family", "parameter", "n", "sha256", "answer", "blocks", "front",
                  "prefix", "nodes", "work_words", "total", "target", "fits"))
    for family, parameter, data in records:
        t = execute(data)
        audit(data, t)
        f, cap = t.fallback, 2*len(data)+10
        out.writerow((family, parameter, len(data), sha256(data).hexdigest(),
                      "SAT" if t.answer else "UNSAT", t.loads, sum(t.hits),
                      f.steps if f else 0, f.counts.nodes if f else 0,
                      f.words if f else 0, t.steps, cap, int(t.steps <= cap)))


def detail(data):
    t = execute(data)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("pc", "label", "instruction", "steps"))
    label = {pc: name for name, pc in LABELS.items()}
    for pc, (ins, count) in enumerate(zip(CODE, t.hits, strict=True)):
        out.writerow((pc, label.get(pc, ""), " ".join(ins), count))
    label = {pc: name for name, pc in PREFIX.labels.items()}
    label[0] = "prefix"
    for pc, ins in enumerate(PREFIX.source):
        count = t.fallback.hits[pc] if t.fallback else 0
        out.writerow((len(CODE)+pc, label.get(pc, ""), ins, count))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stdin", action="store_true", help="one valid instance")
    mode.add_argument("--by-pc", action="store_true", help="per-instruction trace histogram")
    args = parser.parse_args()
    if args.by_pc:
        detail(sys.stdin.buffer.read())
    else:
        measure([("stdin", 0, sys.stdin.buffer.read())] if args.stdin else cases())
