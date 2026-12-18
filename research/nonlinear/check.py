"""Independent truth columns, mutation tests, exact ledgers and native comparison."""
import argparse
import hashlib
import itertools
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from research.word.check import delayed, invalid, ordered, sparse
from research.word.format import decode, encode
from research.word.solver import fast
from research.word.vm import execute as old_run
from . import family, program, solver, vm

HERE = Path(__file__).resolve().parent
SEED = 327947


def audit_registers():
    """Backward liveness on both successors of every conditional, independent of data."""
    p = program.assemble()
    first = p.labels["ring"]
    live = {pc: set() for pc in range(first, len(p.code))}
    live[p.labels["yes"]] = set()
    live[p.labels["no"]] = set()
    live[p.labels["entry"]] = {"n"}
    records = {}
    for pc in range(first, len(p.code)):
        op, *args = p.code[pc]
        successors = [] if op == "jump" else [pc+1]
        if op in ("jump", "bz", "bnz"):
            successors.append(p.labels[args.pop()])
        write = None if op in ("store", "jump", "bz", "bnz") else args.pop(0)
        reads = {x for x in args if isinstance(x, str)}
        records[pc] = write, reads, successors
    changed = True
    iterations = 0
    while changed:
        changed = False
        iterations += 1
        for pc in reversed(records):
            write, reads, successors = records[pc]
            out = set.union(*(live[x] for x in successors))
            now = (out - {write}) | reads
            if now != live[pc]:
                live[pc] = now
                changed = True
    assert live[first] == {"n"}
    assert program.LOCATION["n"] == program.base().registers["n"]
    for pc, (write, _, successors) in records.items():
        out = set.union(*(live[x] for x in successors))
        if write:
            out.add(write)
        for subset in (live[pc], out):
            assert len(subset) == len({program.LOCATION[x] for x in subset}), (pc, subset)
    return iterations, max(map(len, live.values()))


def truth(f):
    """Enumerate all valuations in parallel for small differential fixtures only."""
    names = sorted({abs(x) for c in f for x in c})
    assert len(names) <= 12
    length = 1 << len(names)
    top = (1 << length) - 1
    col = {}
    for j, x in enumerate(names):
        low = top // (1 + (1 << (1 << j)))
        col[-x], col[x] = low, top ^ low
    good = top
    for c in f:
        mask = 0
        for x in c:
            mask |= col[x]
        good &= mask
    return bool(good)


def small_rings(quick):
    for g in ([2] if quick else [2, 3, 4]):
        options = [(j, p, q, c) for j in range(g if g <= 3 else 2)
                   for p, q in [(1, 2), (1, 3), (2, 3)] for c in (0, 1)]
        for gates in itertools.product(options, repeat=g):
            f = list(family.cnf(gates))
            target = truth(f)
            assert target == family.linear_oracle(gates)
            yield encode(f), target, True


def mutants(quick):
    # Preserve the total 128-word length and final delimiter.
    for sat in (False, True):
        data = family.binary(2, sat, SEED)
        for i in range(127):
            x = struct.unpack_from("<I", data, 4*i)[0]
            candidates = [0, 2, 3, 4, 6, 7, 8, 14, 0xffffffff, x ^ 1]
            if quick:
                candidates = [x ^ 1 if x else 2]
            for y in sorted(set(candidates) - {x, 1}):
                changed = data[:4*i] + struct.pack("<I", y) + data[4*i+4:]
                yield changed, truth(decode(changed)), False


def rich_keys(quick):
    rng = random.Random(SEED)
    for g in ([6, 4096] if quick else [6, 10, 22, 64, 256, 2050, 4094, 4096, 4098, 6000]):
        gates = []
        for i in range(g // 2):
            p, q = sorted(rng.sample(range(1, 1 << 30), 2))
            gates.extend([(i, p, q, 0)] * 2)
        rng.shuffle(gates)
        j, p, q, _ = gates[0]
        gates[0] = j, p, q, 1
        assert not family.linear_oracle(gates)
        yield encode(family.cnf(gates)), False, True
        gates[0] = j, 1, 1 + p, 1
        assert family.linear_oracle(gates)
        yield encode(family.cnf(gates)), True, True


def controls(quick):
    for f in itertools.chain(ordered(3 if quick else 4), sparse(30 if quick else 400),
                             (delayed(d, sat) for d in range(1, 6) for sat in (True, False)),
                             ([[(1 << 4096), -1], [-1 << 4096], [1]], [[-1 << 4096], [1 << 4096]])):
        yield encode(f), truth(f), not f


def check_bound(data, result):
    if not data:
        assert result.steps == 5
        return
    g = len(data) >> 8
    first = program.machine().labels["ring"]
    overhead = sum(result.hits[first:])
    if not result.direct:
        old = old_run(data)
        assert overhead <= 16 + 282*g
        assert result.hits[:first] == old.hits
        assert result.steps == old.steps + overhead
        return
    assert len(data) == g*256 and 2 <= g <= 1 << 29
    assert result.work <= 4*g
    assert sum(result.hits[255:553]) <= 16 + 282*g
    if g >= 4096:
        assert result.steps <= 412*g + 61540
    elif g == 2:
        assert result.steps <= 636
    else:
        assert result.steps <= 478*g + 135
    assert result.steps <= 2*len(data) + 10


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    first = program.machine().labels["ring"]
    assert (HERE / "listing.txt").read_text() == "\n".join(program.assemble().listing()) + "\n"
    assert (HERE / "physical.txt").read_text() == "\n".join(program.machine().listing()) + "\n"
    iterations, max_live = audit_registers()
    print("seed", SEED, "slots", len(program.machine().code), "physical", len(program.SLOTS),
          "liveness_iterations", iterations, "peak_live", max_live)
    flags = ["-std=c++17", "-Wall", "-Wextra", "-Wconversion", "-Wsign-conversion", "-Werror"]
    flags += ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
    print("domain recognized-SAT recognized-UNSAT other-SAT other-UNSAT digest")
    totals, used = [0] * 4, set()
    with tempfile.TemporaryDirectory() as temp, tempfile.TemporaryFile() as packets:
        exe = str(Path(temp) / "nonlinear")
        subprocess.run([os.getenv("CXX", "g++"), *flags, str(HERE / "solver.cpp"), "-o", exe], check=True)
        expected = bytearray()
        for source in (small_rings, mutants, rich_keys, controls):
            counts, digest = [0] * 4, hashlib.sha256()
            for data, target, accepted in source(args.quick):
                r = vm.execute(data)
                assert r.answer == target == solver.solve(data)
                assert r.direct == accepted
                assert solver.ring(data) == (target if accepted else None)
                check_bound(data, r)
                if len(used) < len(r.hits):
                    used.update(i for i, hit in enumerate(r.hits) if hit)
                packet = str(len(data)).encode() + b"\n" + data
                packets.write(packet)
                direct = accepted or fast(data) is not None
                line = (b"SAT" if target else b"UNSAT") + (b" D\n" if direct else b" S\n")
                expected.extend(line)
                digest.update(packet + line + f"{r.steps} {r.work}\n".encode())
                counts[2*int(not accepted) + int(not target)] += 1
            totals = [a+b for a, b in zip(totals, counts)]
            print(source.__name__, *counts, digest.hexdigest(), flush=True)
        bad = 0
        for data in invalid():
            packets.write(str(len(data)).encode() + b"\n" + data)
            expected.extend(b"INVALID\n")
            bad += 1
        packets.seek(0)
        p = subprocess.run([exe, "--batch"], stdin=packets, stdout=subprocess.PIPE, check=True)
        assert p.stdout == expected
    print("total", *totals, "valid", sum(totals), "invalid", bad)
    missing = set(range(len(program.machine().code))) - used
    print("coverage", len(used), "missing", sorted(missing))
    assert not (missing & set(range(first, len(program.machine().code))))
    print("PASS")


if __name__ == "__main__":
    main()
