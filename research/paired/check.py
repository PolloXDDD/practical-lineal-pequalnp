"""Compare both kernels, charged instructions and exhaustive assignment oracles."""
import argparse
import hashlib
import itertools
import os
from pathlib import Path
import subprocess
import tempfile

from ..word.check import invalid, ordered, sparse, truth
from ..word.format import encode
from ..word.program import Program
from ..word.vm import execute as run
from .family import ring, link, grid
from .program import assemble, execute
from .solver import fast, solve

HERE = Path(__file__).resolve().parent


def criterion(f):
    if len(f) % 8 or any(len(c) != 3 for c in f):
        return None
    g, bit = len(f) // 8, 0
    for i in range(g):
        p = abs(f[8*i][2])
        if p % 2:
            return None
        for j in range(2):
            rhs = 0
            for u in range(4):
                w, z, q = f[8*i + 4*j + u]
                if (abs(w), abs(z), abs(q)) != (2*i + 1, 2*((i+j) % g + 1), p):
                    return None
                if (w < 0, z < 0) != (u >= 2, u % 2 == 1):
                    return None
                excluded = (w < 0) ^ (z < 0) ^ (q < 0)
                if u == 0:
                    rhs = not excluded
                    bit ^= rhs
                elif rhs == excluded:
                    return None
    return not bit


def chunks(x):
    bitlen = (2 * abs(x)).bit_length()
    return 0 if bitlen <= 32 else (bitlen + 30) // 31


def charge(f):
    if not f:
        return 6
    cost = (len(f) // 8) * 169 + 8
    for c in f:
        for x in c[:2]:
            m = chunks(x)
            if m:
                cost += 4 + 8*m
    for c in f[::8]:
        m = chunks(c[2])
        if m:
            cost += 60*m - 22
    return cost


def mutations():
    for p in (2, (1 << 31), (1 << 62) + 6):
        source = list(ring([(p, 0, 1), (p, 1, 1)]))
        for j, c in enumerate(source):
            yield source[:j]
            yield source[:j] + [c + [1]] + source[j+1:]
            yield source[:j] + [[]] + source[j+1:]
            for t in range(3):
                yield source[:j] + [c[:t]] + source[j+1:]
                for x in (1, 2, -1, -2, -c[t], c[t] + (1 << 31),
                          c[t] + (1 << 62), c[t] + (1 << 92)):
                    if not x:
                        continue
                    yield source[:j] + [c[:t]+[x]+c[t+1:]] + source[j+1:]
        yield source + [[]]
        yield source + source
        yield source[::-1]


def domains(quick):
    yield "ordered", ordered(4 if quick else 5)
    yield "rings", (list(ring(edges)) for g in range(1, 3 if quick else 4)
                    for edges in itertools.product(
                        itertools.product((2, 4, 6, 2**31), (0, 1), (0, 1)), repeat=g))
    yield "mutations", mutations()
    yield "long", (list(ring([(2**j + 2, 1, b)]))
                   for j in [31, 32, 60, 61, 62, 124, 511, 4096, 32768] for b in [0, 1])
    yield "sparse", sparse(60 if quick else 500)
    yield "continuation", iter([[[1 << 30], [-1 << 30], [(1 << 31) + (1 << 30)]],
                               [[1, -1, 2, 3, 4, 5, 6, 7], [-7], [7]]])
    yield "grids", (list(grid(m, sat)) for m in (2, 3, 9, 32) for sat in (False, True))


def fixture():
    """Exercise long expected codes without storing billions of earlier links.

    Only a local comparison test. Replacing the initial ordinal is separate
    from solver runs. These are excluded from end-to-end coverage.
    """
    orig = assemble()
    pcs = set()
    count = 0
    for index in ((1 << 30) - 2, (1 << 30) - 1, 1 << 30, (1 << 60) - 1, 1 << 60):
        def high():
            p = Program(orig.code.copy(), orig.labels, orig.registers)
            assert p.code[1] == ("mov", "w", 2)
            p.code[1] = ("mov", "w", 4 * index + 2)
            return p
        for b in (0, 1):
            f = [*link(index, False, 1 << 60, b, 0), *link(index + 1, True, 6, 1, 1)]
            result = run(encode(f), high, 10, modulo_sub=True)
            assert result.direct and result.answer == (b == 0)
            assert result.steps == charge(f)
            pcs.update(i for i, c in enumerate(result.hits) if c)
            count += 1
        run_cache_clear()
    return pcs, count


def run_cache_clear():
    from ..word.vm import compile_code
    compile_code.cache_clear()


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--sanitize", action="store_true")
    args = ap.parse_args()
    p = assemble()
    assert "\n".join(p.listing()) + "\n" == (HERE / "listing.txt").read_text()
    flags = ["-std=c++17", "-Werror", "-Wall", "-Wextra", "-Wsign-conversion", "-Wconversion"]
    flags += ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
    prev = [0] * 4
    reached = set()
    print("slots", len(p.code), "registers", len(p.registers))
    print("domain direct-SAT direct-UNSAT search-SAT search-UNSAT digest")
    with tempfile.TemporaryDirectory() as temp, tempfile.TemporaryFile() as records:
        exe = str(Path(temp) / "paired")
        subprocess.run([os.getenv("CXX", "g++"), *flags, str(HERE / "solver.cpp"), "-o", exe], check=True)
        expected = bytearray()
        for name, cases in domains(args.quick):
            digest = hashlib.sha256()
            counts = [0] * 4
            for f in cases:
                data = encode(f)
                direct = criterion(f)
                answer = direct if name == "grids" and len(f) > 32 else truth(f)
                r = execute(data)
                assert r.answer == answer == solve(data)
                assert r.direct == (direct is not None) and fast(data) == direct
                if r.direct:
                    assert r.steps == charge(f) and r.work == 0
                    assert r.steps <= 2*len(data) + 8 - 23*(len(f)//8)
                else:
                    prefix = sum(r.hits[:p.labels["build"]]) - 2
                    assert prefix <= 2*len(data)+10
                    assert r.steps <= 60 + 132*len(data) + (17*(len(data)//4)+16)*r.nodes
                reached.update(j for j, t in enumerate(r.hits) if t)
                counts[2*int(not r.direct) + int(not answer)] += 1
                line = (b"SAT" if answer else b"UNSAT") + (b" D\n" if r.direct else b" S\n")
                packet = str(len(data)).encode() + b"\n" + data
                records.write(packet)
                expected.extend(line)
                digest.update(packet + line + f"{r.steps} {r.work} {r.nodes}\n".encode())
            print(name, *counts, digest.hexdigest(), flush=True)
            prev = [a + b for a, b in zip(prev, counts)]
        bad = 0
        for data in invalid():
            records.write(str(len(data)).encode() + b"\n" + data)
            expected.extend(b"INVALID\n")
            bad += 1
        records.seek(0)
        proc = subprocess.run([exe, "--batch"], stdin=records, stdout=subprocess.PIPE, check=True)
        assert proc.stdout == expected
    print("total", *prev, "valid", sum(prev), "invalid", bad)
    pcs, count = fixture()
    print("coverage", len(reached), "of", len(p.code), "with", count, "ordinal fixtures", len(reached | pcs))
    assert reached | pcs == set(range(len(p.code))), sorted(set(range(len(p.code))) - reached - pcs)
    print("PASS")


if __name__ == "__main__":
    main()
