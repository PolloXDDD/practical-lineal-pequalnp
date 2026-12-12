"""Check scalar costs, full parser output, answer and events on finite domains."""
import argparse
from hashlib import sha256
from itertools import chain

from ..check import independent_parse, lexical, ordered, random_instances, truth_table
from ..families import deep, dense, dense_length, full, star
from ..prefix import Counts, solve
from . import lean
from .machine import Program, Run, assemble, audit, execute, path_costs, step_bound, visit_bounds


def samples() -> list[bytes]:
    """Short traces for paired executions of the Python and Lean interpreters."""
    return [
        b"", b"c only a comment", b"p cnf 0 0", b"p cnf 0 1\n0",
        b"p cnf 0 2\n0 0\n", b"p cnf 1 1\n1 0", b"p cnf 1 1\n-1 0",
        b"p cnf 2 2\n1 1 0 -1 0", b"p cnf 2 1\n1 -1 0",
        b"\tc zero\x00\np\vcnf\f00042 02\r\n41 -42 0\n\tc\n-41\n0\nc",
        b"p cnf 20 1\n10 1 -10 0", b"p cnf 9 1\n4 -3\n4\n0",
        b"p cnf 2 1\n-0 0", b"p cnf 1 1\n1", b"p cnf 1 0\n0",
        b"p cnf 5 2\n51 0", b"p cnf 50 1\n51 0", b"p cnf 1 1\n+1 0",
        b"p cnf 000 1\n1 0", b"p cnf 0 0\nc\xff", b"p cnf 1\n1 1 0",
        b"p cnf 0 0 0", b"p cnf 9 99999999", b"p cnf 0 0\n\xff",
        full(2, False), full(2, True), star(3, False), star(3, True),
        dense(2, False), dense(2, True), deep(3),
    ]


def pairs():
    for k in range(2, 11):
        for extra in range(4):
            a, b = dense(k, False, extra), dense(k, True, extra)
            if (len(a) != dense_length(k) + extra or len(a) != len(b)
                    or sum(x != y for x, y in zip(a, b)) != 1):
                raise AssertionError((k, extra, a, b))
            yield a
            yield b


def domains():
    yield "fixtures", samples()
    yield "lexical", lexical()
    yield "ordered", chain.from_iterable(ordered(k, 3) for k in range(3))
    yield "random", random_instances(250)
    yield "full", (full(k, sat) for k in range(1, 10) for sat in (False, True))
    yield "star", (star(k, sat) for k in range(3, 10) for sat in (False, True))
    yield "dense", pairs()


def verify(p: Program, data: bytes, r: Run, pair: bool) -> str:
    audit(p, r, len(data))
    expected = independent_parse(data)
    if (r.formula != expected or r.bad != (expected is None)):
        raise AssertionError(("parse mismatch", data, r.formula, expected))
    if expected is None:
        if r.decision or r.counts != Counts():
            raise AssertionError(("invalid file reached search", data))
        return "INVALID"
    counts = Counts()
    answer = solve(expected, counts)
    if answer != truth_table(expected) or (r.decision, r.counts) != (answer, counts):
        raise AssertionError(("search mismatch", data, r, answer, counts))
    if pair:
        k = expected.variables
        if (answer != (expected.clauses[-1] == [-1, -2])
                or counts.nodes != 2**k + 1 + int(answer)
                or counts.flips != 2 ** (k - 1)):
            raise AssertionError(("pair mismatch", data, counts))
    return "SAT" if answer else "UNSAT"


def check_costs(p: Program) -> None:
    paths = path_costs(p)
    print(f"registers={len(p.registers)} instructions={len(p.code)}")
    print("path maxima", *(f"{k}={v}" for k, v in paths.items()))
    # The functions of n,N,C,L,F are affine. Check the origin and each basis vector.
    for index in range(6):
        n = int(index == 1)
        counts = Counts(*(int(index == i) for i in range(2, 6)))
        bounds = visit_bounds(n, counts)
        computed = sum(paths[name] * limit for name, limit in bounds.items())
        if computed != step_bound(n, counts):
            raise AssertionError((computed, step_bound(n, counts)))
    print("T <= 85 + 339n + 17N + 22C + 15L")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="rebuild Scalar.lean and run short traces")
    args = parser.parse_args()
    p = assemble()
    check_costs(p)
    covered = set()
    total = dict(SAT=0, UNSAT=0, INVALID=0)
    for domain, cases in domains():
        digest = sha256()
        counts = dict.fromkeys(total, 0)
        for data in cases:
            r = execute(p, data)
            status = verify(p, data, r, domain == "dense")
            counts[status] += 1
            total[status] += 1
            if len(covered) < len(p.code):
                covered.update(i for i, count in enumerate(r.hits) if count)
            digest.update(f"{len(data)}\n".encode() + data)
            digest.update(f"{status} {r.words} {r.counts} {r.hits}\n".encode())
        print(domain, *(f"{k}={v}" for k, v in counts.items()), digest.hexdigest(), flush=True)
    if len(covered) != len(p.code):
        raise AssertionError(("unvisited instructions", sorted(set(range(len(p.code))) - covered)))
    print("records", sum(total.values()), *(f"{k}={v}" for k, v in total.items()),
          "instruction addresses visited", len(covered), flush=True)
    if args.lean:
        lean.check(p, samples())


if __name__ == "__main__":
    main()
