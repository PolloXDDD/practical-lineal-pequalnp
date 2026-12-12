"""Run from repository root with python3 -m research.packed.check."""
from itertools import product
from pathlib import Path
import hashlib
import os
import subprocess
import tempfile

from reference.dimacs import parse
from reference.check import truth_table
from .program import execute

HERE = Path(__file__).resolve().parent


def emit(d: int, digits: bytes) -> bytes:
    if d <= 0 or len(digits) % d:
        raise ValueError("positive width and complete names required")
    return (b"p cnf " + b"9" * d + b" 2\n"
            + b"".join(digits[i:i + d] + b" " for i in range(0, len(digits), d))
            + b"0\n-" + b"1" * d + b" 0\n")


def cases():
    for d in range(1, 9):
        for k in range(0, 1 + 16 // d):
            for digits in product(b"12", repeat=d * k):
                yield emit(d, bytes(digits))
    for d in range(1, 33):
        for j in range(d * d):
            yield emit(d, b"1" * j + b"2" + b"1" * (d * d - j - 1))


def run(tmp: Path):
    exe = tmp / "packed"
    subprocess.run([os.getenv("CXX", "c++"), "-std=c++17", "-Werror", "-Wall",
                    "-Wextra", "-O2", str(HERE / "packed.cpp"), "-o", str(exe)],
                   check=True)
    ledger = hashlib.sha256()
    results = [0, 0]
    tail_lengths = set()
    with (tmp / "records").open("wb") as batch, (tmp / "want").open("wb") as answers:
        for raw in cases():
            expected = truth_table(parse(raw))
            answer = execute(raw)
            n = len(raw)
            assert answer == execute(raw, slack=0) and answer.answer == expected
            assert answer.cost <= 18 + 9 * ((n - 1) // 8) <= 2 * n + 10
            assert answer.loads <= (n - 1) // 8
            tail_lengths.add(n % 8)
            results[int(expected)] += 1
            item = str(n).encode() + b"\n" + raw
            label = b"SAT\n" if expected else b"UNSAT\n"
            batch.write(item)
            answers.write(label)
            ledger.update(item + label + str(answer.cost).encode() + b"\n")
    with (tmp / "records").open("rb") as batch:
        got = subprocess.run([str(exe)], stdin=batch, stdout=subprocess.PIPE, check=True)
    assert got.stdout == (tmp / "want").read_bytes()
    assert tail_lengths == set(range(8))
    print("Differential records (including repeats)")
    print("UNSAT", results[0], "SAT", results[1], "tail residues", sorted(tail_lengths))
    print("sha256", ledger.hexdigest())
    print("Base family, all ones")
    print("d n loads steps cap")
    for d in (1, 2, 4, 8, 16, 64, 128, 256, 512, 1024):
        raw = emit(d, b"1" * (d * d))
        answer = execute(raw)
        n = d * d + 3 * d + 15
        assert len(raw) == n and not answer.answer
        assert answer.cost == 18 + 9 * ((n - 1) // 8)
        print(d, n, answer.loads, answer.cost, 2 * n + 10)
    # Single-byte change *outside* the promise, still a valid DIMACS file.
    mismatch = emit(1, b"3")
    assert truth_table(parse(mismatch)) == execute(mismatch).answer
    mismatch = emit(1, b"4")
    assert truth_table(parse(mismatch)) and not execute(mismatch).answer
    print("Negative control outside the promise: 4 instead of 1 is missed.")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    with tempfile.TemporaryDirectory() as work:
        run(Path(work))
