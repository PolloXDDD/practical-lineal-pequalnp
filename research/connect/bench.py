"""End-to-end machine instruction counts on explicit valid streams."""
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from ..word.check import delayed
from ..word.format import encode
from ..word.vm import execute
from .check import B, ledger, majority
from .program import assemble
from .solver import solve


def cases():
    yield "empty", 0, 0, [], True
    yield "empty-clause", 0, 0, [[]], False
    for u in (41, 42):
        yield "size-cut", 1, u, [[1]] * u, True
        yield "size-cut", 1, u, [[1]] * (u - 1) + [[-1]], False
    for start in (1, B - 6, B):
        sizes = (6, 7, 10, 20, 100, 1000, 10000) if start == 1 else (6, 7, 10, 20, 100, 1000)
        for k in sizes:
            for sat in (True, False):
                yield "majority", start, k, list(majority(k, sat, start)), sat
    # Here projections happen inside the unfinished clause. Such inputs
    # distinguish a linear scan from a scan achieving the smaller constant.
    for k in (7, 100, 1000, 10000):
        yield "wide", 1, k, [list(range(1, k + 1))], True
    for d in (1, 2, 4, 6, 8, 10, 12):
        for sat in (True, False):
            yield "return", 1, d, delayed(d, sat), sat


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("family", "start", "parameter", "bytes", "decision", "steps", "budget",
                  "spare", "work_words", "search_nodes", "sha256"))
    with tempfile.TemporaryDirectory() as d:
        source = Path(__file__).with_name("solver.cpp")
        exe = str(Path(d) / "connect")
        subprocess.run([os.getenv("CXX", "g++"), "-std=c++17", "-O3", str(source), "-o", exe], check=True)
        for family, start, param, f, sat in cases():
            data = encode(f)
            n = len(data)
            check = subprocess.run([exe], input=data, stdout=subprocess.PIPE, check=True)
            answer = "SAT" if sat else "UNSAT"
            assert check.stdout == (answer + "\n").encode()
            r = execute(data, build=assemble, direct_overhead=None, modulo_sub=True)
            assert r.answer == solve(data) == sat
            # Independent set-based ledger for small cases. Large cases have
            # a closed formula in the accompanying note.
            if param <= 100:
                direct, steps = ledger(f, n)
                assert r.direct == (direct is not None)
                assert not r.direct or (steps == r.steps and direct == sat)
            if family == "majority":
                assert r.direct
                if start == 1:
                    assert r.steps == 2*n + 50 - (6 + 80*(param-5)) + 28*(param-6)
                    assert r.steps <= 2*n + 10
                if start == B:
                    assert r.steps == 2*n + 48 - (12 + 100*(param-5)) + 25*(param-6)
            if family == "wide" and n >= 336:
                assert r.steps == 2*n + 50 - param + 49*(param-6)
            out.writerow((family, start, param, n, answer, r.steps, 2*n+10, 2*n+10-r.steps,
                          r.work, r.nodes, hashlib.sha256(data).hexdigest()))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
