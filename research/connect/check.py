"""Differential tests and independently reconstructed exact path charges."""
import argparse
import hashlib
from itertools import combinations, product
import os
from pathlib import Path
import random
import subprocess
import tempfile

from ..word.check import delayed, invalid, sparse, truth
from ..word.format import encode, decode
from ..word.vm import execute
from .program import CUTOFF, LANES, assemble
from .solver import fast, solve

HERE = Path(__file__).resolve().parent
B = 1 << 31
SEED = 0x600C
STATES = set(product((False, True), repeat=6))


def project(states):
    return {row[1:] + (v,) for row in states for v in (False, True)}


def token_words(x):
    return 1 if abs(x) < B else 1 + ((2 * abs(x) + int(x < 0)).bit_length() + 30) // 31


def ledger(formula, n):
    """Ordinary sets of assignments. Use decoded labels and charge whole paths."""
    steps = 2
    if n < CUTOFF:
        steps += 4
        states = STATES
        for c in formula:
            for x in c:
                if abs(x) > 6:
                    steps += 8 if abs(x) >= B else 5
                    break
                steps += 8
            else:
                states = {row for row in states if any(row[abs(x) - 1] == (x > 0) for x in c)}
                if not states:
                    return False, steps + 7
                steps += 8
                continue
            break
        else:
            return True, steps + 2
    if not formula[0]:
        return False, steps + 5
    first = abs(formula[0][0])
    base = B if first >= B else first if first > 6 else 1
    long = first >= B
    steps += 43 if long else 46 if first > 6 else 45
    states = STATES
    for c in formula:
        if not c:
            return False, steps + (7 if long else 8)
        hits = set()
        lanes = 0
        for j, x in enumerate(c):
            name = abs(x)
            if not base <= name <= base + 6:
                return None, None
            if long != (name >= B):
                long = not long
                steps += 4
                lanes = 0
            if name == base + 6:
                steps += (25 if long else 28) + (21 if j else 0)
                lanes = 0
                states = project(states)
                hits = project(hits)
                base += 1
            hits |= {row for row in states if row[name - base] == (x > 0)}
            steps += 8 * token_words(x) - (1 if j else 2)
            if j:
                lanes += 1
                if lanes == LANES:
                    steps += 1
                    lanes = 0
        states = hits
        steps += 8 if long else 9
    return bool(states), steps + 3


def majority(size, sat, start=1):
    """Consecutive majority-of-five gates in signed coordinates, with endpoints."""
    assert size >= 6
    def y(i):
        return i if i & 1 else -i
    for i in range(start, start + 5):
        yield [y(i)]
    for z in range(start + 5, start + size):
        for triple in combinations(range(z - 5, z), 3):
            yield [y(z), *(-y(i) for i in triple)]
            yield [-y(z), *(y(i) for i in triple)]
    yield [y(start + size - 1) * (1 if sat else -1)]


def ordered(max_length):
    yield []
    for length in range(1, max_length + 1):
        for prefix in product(range(-7, 8), repeat=length-1):
            f = [[]]
            for x in prefix:
                if x:
                    f[-1].append(x)
                else:
                    f.append([])
            yield f


def boundary_ordered(length):
    labels = [B - 6, B - 5, B - 1, B, B + 1]
    pool = [0, *labels, *(-v for v in labels)]
    for prefix in product(pool, repeat=length-1):
        f = [[]]
        for x in prefix:
            if x:
                f[-1].append(x)
            else:
                f.append([])
        yield f


def shifts():
    for start in (1, B - 6, B):
        for signs in product((1, -1), repeat=6):
            forced = [s * (start + j) for j, s in enumerate(signs)]
            for old, new, final in product((1, -1), repeat=3):
                yield [[x] for x in forced] + [[old * start, new * (start + 6)], [final * (start + 6)]]
    # Every lane and both directions of type change. Multiple shifts per clause.
    for start in (1, 23, B - 6, B):
        for k in range(1, 19):
            yield [[start] * k + [start + 6, start + 7, start + 8], [-(start+6)]]
            yield [[start] * k, [start + 6] * k, [start + 7] * k, []]
            yield [[start] * k + [start + 6, start]]
    for last in (0, 1, 2):
        a = B - 6
        yield [[a, B, a + 1, B + 1, -(a + 2), -(B + 2)], [B - 1 + last]]
        yield [[a], [B], [B - 1], [B + 1], [B - 1], [B - 1 + last]]
    # The high-digit candidate must be checked, even when the low 31 bits agree.
    for e in (32, 62, 63, 100, 300, 32768):
        for d in (0, 1, 6):
            yield [[B], [(1 << e) + B + d], [-B]]
            yield [[1], [(1 << e) + 1 + d], [-1]]
    for u in (40, 41, 42, 43, 50, 200):
        yield [[1]] * u
        yield [[-6]] * u + [[6]]
        yield [[]] + [[6]] * u
        yield [[-6]] * u + [[]]
        yield [[1, -2, 3, -4, 5, -6] * u]
        yield [[B]] * u + [[]]


def moving(count):
    r = random.Random(SEED)
    for _ in range(count):
        start = r.choice((1, B, B-6, B-1, 7000))
        lower = start
        f = [[start]]
        for _ in range(r.randint(1, 14)):
            c = []
            for _ in range(r.randint(1, 15)):
                v = r.randint(lower, min(start + 8, lower + 6))
                if v == lower + 6:
                    lower += 1
                c.append(r.choice((v, -v)))
            f.append(c)
        if r.randrange(4) == 0:
            f.append([start])
        yield f


def cases(quick):
    yield "ordered", ordered(4 if quick else 5), False
    yield "boundary", boundary_ordered(4 if quick else 5), False
    yield "forget", shifts(), False
    yield "moving", moving(100 if quick else 2000), False
    yield "sparse", sparse(50 if quick else 1000), False
    yield "delayed", (delayed(d, a) for d in range(1, 6 if quick else 10) for a in (False, True)), False
    yield "connected", (list(majority(n, a, b)) for n in (6, 7, 9, 11)
                        for a in (False, True) for b in (1, B - 6, B)), True


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    arg = argparse.ArgumentParser()
    arg.add_argument("--quick", action="store_true")
    arg.add_argument("--sanitize", action="store_true")
    opts = arg.parse_args()
    p = assemble()
    assert (HERE / "listing.txt").read_text() == "\n".join(p.listing()) + "\n"
    flags = ["-std=c++17", "-Wall", "-Wextra", "-Wsign-conversion", "-Wconversion", "-Werror"]
    flags += ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if opts.sanitize else ["-O3"]
    print("seed", SEED, "slots", len(p.code), "registers", len(p.registers))
    print("domain direct-SAT direct-UNSAT search-SAT search-UNSAT in-budget digest")
    with tempfile.TemporaryDirectory() as temp, tempfile.TemporaryFile() as records:
        exe = str(Path(temp) / "connect")
        subprocess.run([os.getenv("CXX", "g++"), *flags, str(HERE / "solver.cpp"), "-o", exe], check=True)
        expected = bytearray()
        total = [0] * 5
        used = set()
        for name, cases_iter, majority_cases in cases(opts.quick):
            counts = [0] * 5
            digest = hashlib.sha256()
            for f in cases_iter:
                data = encode(f)
                assert decode(data) == f
                n = len(data)
                target = truth(f)
                decision, charge = ledger(f, n)
                run = execute(data, build=assemble, direct_overhead=None, modulo_sub=True)
                assert fast(data) == decision and run.direct == (decision is not None), f
                assert solve(data) == run.answer == target, f
                if run.direct:
                    assert charge == run.steps and run.work in (0, 12), (f, charge, run.steps)
                if all(abs(x) <= 6 for c in f for x in c) or (majority_cases and f[0] == [1]):
                    assert run.direct and run.steps <= 2 * n + 10, f
                k = len({abs(x) for c in f for x in c})
                assert run.nodes <= (1 << (max(0, k - 5) + 1)) - 1
                assert run.steps <= 128 + 150 * n + (17 * (n // 4) + 16) * run.nodes
                assert run.work <= 26 * n + 15
                used.update(i for i, count in enumerate(run.hits) if count)
                packet = str(n).encode() + b"\n" + data
                records.write(packet)
                line = (b"SAT" if target else b"UNSAT") + (b" D\n" if run.direct else b" S\n")
                expected.extend(line)
                digest.update(packet + line + f"{run.steps} {run.nodes} {run.work}\n".encode())
                counts[2 * int(not run.direct) + int(not target)] += 1
                counts[4] += int(run.steps <= 2 * n + 10)
            print(name, *counts, digest.hexdigest(), flush=True)
            total = [a + b for a, b in zip(total, counts)]
        bad = 0
        for raw in invalid():
            try:
                decode(raw)
            except ValueError:
                bad += 1
            else:
                raise AssertionError(raw)
            records.write(str(len(raw)).encode() + b"\n" + raw)
            expected.extend(b"INVALID\n")
        records.seek(0)
        result = subprocess.run([exe, "--batch"], stdin=records, stdout=subprocess.PIPE, check=True)
        assert result.stdout == expected
        print("total", *total, "valid", sum(total[:4]), "invalid", bad)
        print("instruction coverage", len(used), "of", len(p.code))
        assert len(used) == len(p.code), sorted(set(range(len(p.code))) - used)
        print("PASS")


if __name__ == "__main__":
    main()
