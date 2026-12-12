"""Instruction, visit and workspace counts. No host timings are inferred."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import sys

from ..dimacs import parse
from ..families import deep, dense, full, star
from ..prefix import Counts, solve
from .machine import Program, Run, assemble, audit, execute, step_bound, width


def workloads():
    yield "empty", 0, b"p cnf 0 0", True
    yield "empty_clause", 0, b"p cnf 0 1\n0", False
    for make in (full, star, dense):
        for k in (4, 8, 10, 12):
            for sat in (False, True):
                yield make.__name__, k, make(k, sat), sat
    for k in (4, 64, 1024, 4096):
        yield "deep", k, deep(k), True
    for d in (1, 4, 16, 64):
        name = b"1" * d
        header = b"p cnf " + b"9" * d + b" 2\n"
        body = (name + b" ") * d + b"0\n-" + name + b" 0\n"
        yield "sensitive", d, header + body, False
        yield "sensitive", d, header + b"2" + body[1:], True


def per_pc(p: Program, r: Run) -> None:
    labels = {i: name for name, i in p.labels.items()}
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("pc", "label", "instruction", "steps"))
    for pc, (source, hits) in enumerate(zip(p.source, r.hits)):
        writer.writerow((pc, labels.get(pc, ""), source, hits))


def measure(p: Program, cases):
    ops = sorted({instr[0] for instr in p.code})
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("family", "parameter", "n", "sha256", "k", "answer",
                     "nodes", "clauses", "literals", "flips", "w", "work_words",
                     "work_bits", "steps", "target", "upper_bound", *ops))
    for family, parameter, data, expected in cases:
        r = execute(p, data)
        n = len(data)
        audit(p, r, n)
        if expected is not None:
            formula = parse(data)
            counts = Counts()
            if (r.formula != formula or solve(formula, counts) != expected
                    or r.counts != counts or r.decision != expected):
                raise AssertionError((family, parameter, expected, r))
        answer = "INVALID" if r.bad else ("SAT" if r.decision else "UNSAT")
        k = "" if r.bad else r.formula.variables
        opcounts = Counter()
        for instr, hits in zip(p.code, r.hits):
            opcounts[instr[0]] += hits
        if sum(opcounts.values()) != r.steps:
            raise AssertionError("opcode totals disagree")
        c = r.counts
        writer.writerow((family, parameter, n, sha256(data).hexdigest(), k, answer,
                         c.nodes, c.clauses, c.literals, c.flips, width(n), r.words,
                         r.words * width(n), r.steps, 2*n + 10, step_bound(n, c),
                         *(opcounts[op] for op in ops)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stdin", action="store_true", help="one instance on standard input")
    mode.add_argument("--by-pc", action="store_true", help="per-instruction counts for standard input")
    args = parser.parse_args()
    p = assemble()
    if args.by_pc:
        data = sys.stdin.buffer.read()
        r = execute(p, data)
        audit(p, r, len(data))
        per_pc(p, r)
    else:
        measure(p, [("stdin", "", sys.stdin.buffer.read(), None)] if args.stdin else workloads())


if __name__ == "__main__":
    main()
