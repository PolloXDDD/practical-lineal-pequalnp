"""Run from repository root with python3 -m research.challenge.check."""
import hashlib
import itertools
import os
from pathlib import Path
import subprocess
import tempfile

from reference.check import independent_parse, truth_table
from reference.dimacs import parse
from research.packed.program import execute as narrow
from .packed import CODE, execute


HERE = Path(__file__).resolve().parent


def emit(e: int, xs) -> bytes:
    return (b"p cnf " + b"1" * (3 + e) + b" 2\n"
            + b"".join(x + b" " for x in xs) + b"0\n-1 0\n")


def compact():
    for e in (0, 1):
        for count in range(9):
            for xs in itertools.product((b"1", b"2", b"111"), repeat=count):
                yield emit(e, xs)


def changes():
    for n in range(21, 150):
        k, e = divmod(n - 21, 2)
        raw = emit(e, [b"1"] * (k + 1))
        assert len(raw) == n and 2 * k + 1 >= n - 21
        assert not truth_table(parse(raw))
        yield raw
        for i in range(12 + e, 12 + e + 2 * k + 1):
            digit = b"2" if raw[i] == 49 else b"1"
            changed = raw[:i] + digit + raw[i + 1:]
            assert len(changed) == n and raw[i] != changed[i]
            assert truth_table(parse(changed))
            yield changed


def extended():
    for e in (0, 1):
        for i in range(1, (111 if e == 0 else 1111) + 1):
            name = str(i).encode("ascii")
            for left in range(5):
                for right in (0, 5):
                    yield emit(e, [b"1"] * left + [name] + [b"1"] * right)


def large():
    for n in (4187, 4188, 4189, 100_000, 100_001):
        k, e = divmod(n - 21, 2)
        for j in (None, 0, k // 2, k):
            names = [b"1"] * (k + 1)
            if j is not None:
                names[j] = b"2"
            yield emit(e, names)


def lower(n: int, program: int) -> int:
    # Smallest natural number T satisfying Compact.lower.
    need = (2 * n - 54) * (program + 1)
    return max(0, (need + program - 1) // program - 1)


def run(tmp: Path):
    exe = tmp / "packed"
    subprocess.run([os.getenv("CXX", "c++"), "-std=c++17", "-O2", "-Wall",
                    "-Wextra", "-Wconversion", "-Wsign-conversion", "-Werror",
                    str(HERE / "packed.cpp"), "-o", str(exe)], check=True)
    assert len(CODE) == 39
    ledger = hashlib.sha256()
    tails = set()
    print("Differential records including repeats")
    print("domain UNSAT SAT")
    with (tmp / "records").open("wb") as batch, (tmp / "expected").open("wb") as out:
        for domain in (compact, changes, extended, large):
            labels = [0, 0]
            for raw in domain():
                f = parse(raw)
                assert independent_parse(raw) == f
                expected = truth_table(f)
                n = len(raw)
                m = (n - 8) // 8
                t = execute(raw)
                assert t.answer == expected
                assert 1 <= t.loads <= m
                assert t.steps <= 18 + 6 * m - n % 2 <= 2 * n + 10
                if not expected:
                    assert t.loads == m and t.steps == 18 + 6 * m - n % 2
                labels[expected] += 1
                tails.add(n % 8)
                frame = str(n).encode("ascii") + b"\n" + raw
                line = b"SAT\n" if expected else b"UNSAT\n"
                batch.write(frame)
                out.write(line)
                ledger.update(frame + line + f"{t.steps} {t.loads}\n".encode("ascii"))
            print(domain.__name__, *labels)
    with (tmp / "records").open("rb") as batch:
        got = subprocess.run([str(exe)], stdin=batch, stdout=subprocess.PIPE, check=True)
    assert got.stdout == (tmp / "expected").read_bytes()
    assert tails == set(range(8))
    print("n mod 8", sorted(tails))
    print("sha256", ledger.hexdigest())
    print("n base_sensitive scalar_min_P128 cap packed_base")
    for n in (21, 22, 31, 32, 4187, 4188, 4189, 100_000, 100_001):
        k, e = divmod(n - 21, 2)
        raw = emit(e, [b"1"] * (k + 1))
        assert (lower(n, 128) > 2 * n + 10) == (2 * n > 65 * 128 + 54)
        print(n, 2 * k + 1, lower(n, 128), 2 * n + 10, execute(raw).steps)
    merged = emit(0, [b"111"])
    assert truth_table(parse(merged)) and not narrow(merged).answer
    print("Outside earlier packed promise: merging 1 1 into 111 is missed.")
    outside = emit(0, [b"1"]).replace(b"-1", b"-2")
    assert truth_table(parse(outside)) and not execute(outside).answer
    print("Outside new packed promise: changing the negative unit to -2 is missed.")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory))
