"""Rebuild the native kernel, exhaust bounded domains and audit its exact VM ledger."""
import argparse
import hashlib
import itertools
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from .format import decode, encode
from .program import assemble
from .solver import fast, solve
from .vm import execute

HERE = Path(__file__).resolve().parent
SEED = 0xA510F


def truth(f):
    names = sorted({abs(x) for c in f for x in c})
    for bits in itertools.product((1, -1), repeat=len(names)):
        trues = {v * b for v, b in zip(names, bits)}
        if all(not trues.isdisjoint(c) for c in f):
            return True
    return False


def direct_oracle(f):
    """Independent logical version of the two tests. Stops before an escape."""
    core = []
    for c in f:
        if any(abs(x) >= (1 << 31) for x in c):
            return None if truth(core) else False
        if all(abs(x) <= 5 for x in c):
            core.append(c)
    if not truth(core):
        return False
    folded = [[x if abs(x) <= 5 else (5 if x > 0 else -5) for x in c] for c in f]
    return True if truth(folded) else None


def ordered(max_cells):
    # Every canonical stream over 1..6 of at most max_cells words.
    yield []
    for count in range(1, max_cells + 1):
        for slots in itertools.product(range(-6, 7), repeat=count-1):
            formula = [[]]
            for x in slots:
                if x:
                    formula[-1].append(x)
                else:
                    formula.append([])
            yield formula


def subsets(k):
    universe = [tuple(i * s for i, s in enumerate(signs, 1))
                for signs in itertools.product((-1, 1), repeat=k)]
    for mask in range(1 << len(universe)):
        yield [list(c) for i, c in enumerate(universe) if (mask >> i) & 1]


def sparse(count):
    rng = random.Random(SEED)
    pool = [1, 2, 3, 4, 5, 6, 9, 37, 2**30, 2**31-1, 2**31, 2**31+1,
            2**32, 2**60-1, 2**61+1, 2**64, (1 << 300) + 3]
    for _ in range(count):
        names = rng.sample(pool, rng.randint(1, 9))
        yield [[rng.choice((-1, 1)) * rng.choice(names)
                for _ in range(rng.randrange(1, 6))] for _ in range(rng.randint(0, 17))]


def delayed(d, sat):
    k = d + 5
    first = [1, -1, *range(2, k+1)]
    return [first, [-k], *[[i, k] for i in range(5, k)], *([] if sat else [[k]])]


def invalid():
    pack = lambda *a: struct.pack(f"<{len(a)}I", *a)
    yield from (b"\x00", b"\x01\x00", b"\0\0\0", pack(2), pack(1), pack(1, 2, 0),
                pack(1, 0x80000002, 1, 0), pack(1, 0x80000002), pack(1, 0x80000002, 0, 0),
                pack(0, 2), pack(0, 1, 0x80000000, 2), pack(1, 0, 0))


def domains(quick):
    yield "ordered", ordered(4 if quick else 5)
    yield "full-width subsets", subsets(3 if quick else 4)
    yield "sparse", sparse(100 if quick else 2000)
    yield "delayed", (delayed(d, a) for d in range(1, 6 if quick else 12) for a in [False, True])
    yield "long-trie-prefixes", iter([
        [[1 << 30], [-((1 << 31) + (1 << 30))]],
        [[1 << 30], [-1 << 30], [(1 << 31) + (1 << 30)]],
        [[1 << 32768, -3], [-(1 << 32768)], [3]],
        [[1 << 32768], [-(1 << 32768)]],
    ])


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--sanitize", action="store_true")
    args = ap.parse_args()
    program = assemble()
    assert (HERE / "listing.txt").read_text() == "\n".join(program.listing()) + "\n"
    flags = ["-std=c++17", "-Wall", "-Wextra", "-Wsign-conversion", "-Wconversion", "-Werror"]
    flags += ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
    with tempfile.TemporaryDirectory() as temp:
        exe = str(Path(temp) / "word")
        subprocess.run([os.getenv("CXX", "g++"), *flags, str(HERE / "solver.cpp"), "-o", exe], check=True)
        used = set()
        total = [0] * 4
        print("seed", SEED, "slots", len(program.code), "registers", len(program.registers))
        print("domain direct-SAT direct-UNSAT search-SAT search-UNSAT digest")
        with tempfile.TemporaryFile() as records:
            expected = bytearray()
            for name, cases in domains(args.quick):
                counts = [0] * 4
                digest = hashlib.sha256()
                for f in cases:
                    data = encode(f)
                    assert decode(data) == f
                    target = truth(f)
                    direct = direct_oracle(f)
                    run = execute(data)
                    assert run.answer == target == solve(data), f
                    assert fast(data) == direct and run.direct == (direct is not None)
                    if run.direct:
                        assert run.steps <= 2 * len(data) + 8 and run.work == 0
                        if run.answer and data:
                            assert run.steps == 2 * len(data) + 8
                    k = len({abs(x) for c in f for x in c})
                    assert run.nodes <= (1 << (max(0, k - 5) + 1)) - 1
                    assert run.steps <= 52 + 132 * len(data) + (17 * (len(data) // 4) + 16) * run.nodes
                    assert run.work <= 26 * len(data) + 15
                    if name == "delayed":
                        assert run.nodes == (1 << (k - 4)) - 1 - int(target)
                    used.update(i for i, x in enumerate(run.hits) if x)
                    packet = str(len(data)).encode() + b"\n" + data
                    records.write(packet)
                    line = (b"SAT" if target else b"UNSAT") + (b" D\n" if run.direct else b" S\n")
                    expected.extend(line)
                    digest.update(packet + line + f"{run.steps} {run.nodes} {run.work}\n".encode())
                    counts[2 * int(not run.direct) + int(not target)] += 1
                total = [x+y for x, y in zip(total, counts)]
                print(name, *counts, digest.hexdigest(), flush=True)
            bad = 0
            for data in invalid():
                try:
                    decode(data)
                except ValueError:
                    bad += 1
                else:
                    raise AssertionError(data)
                records.write(str(len(data)).encode() + b"\n" + data)
                expected.extend(b"INVALID\n")
            records.seek(0)
            proc = subprocess.run([exe, "--batch"], stdin=records, stdout=subprocess.PIPE, check=True)
            assert proc.stdout == expected
        print("total", *total, "valid", sum(total), "invalid", bad)
        print("instruction coverage", len(used), "of", len(program.code))
        assert len(used) == len(program.code)
        print("PASS")


if __name__ == "__main__":
    main()
