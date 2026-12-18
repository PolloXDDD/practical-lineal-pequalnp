"""Exhaust small domains, compare the two kernels and audit the scalar listing."""
import argparse
import hashlib
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

from ..word.check import invalid, ordered, sparse, truth
from ..word.format import encode
from ..word.program import Program
from ..word.vm import execute as interpret
from .family import exclusion, groups, instance, rows
from .program import assemble, execute
from .solver import fast, solve

HERE = Path(__file__).resolve().parent


def criterion(f):
    """Formula-level decision path independent of both stream parsers."""
    g = 0
    while g < len(f) and f[g] == list(range(4*g+1, 4*g+5)):
        g += 1
    if g == len(f):
        return True
    if not g:
        return None
    # All inputs in these domains have g < 2^29. The fixtures below
    # independently exercise the high-ordinal sections of the listing.
    assert g < (1 << 29)
    size = len(encode(f[g:]))
    if (size >> (2*g)) < 4*(g+1):
        return True if all(len(c) == g and all(
            4*j+1 <= -x <= 4*j+4 for j, x in enumerate(c)) for c in f[g:]) else None
    return False if all(a == b for a, b in zip(f[g:], rows(g))) and len(f)-g >= 4**g else None


def charge(g, t, answer, nbytes):
    """Exact direct-path charge in the compact range. t includes any suffix."""
    assert 0 <= g < (1 << 29)
    if not g:
        return 7
    if not t:
        return 6 + 30*g
    if answer:
        return 22 + 30*g + (8*g+6)*t - (8 if (nbytes >> (2*g)) == 0 else 0)
    q = 4**g
    overflow = (q-1)//3
    if g <= 6:
        return 23+33*g+(4*g+5)*q+13*overflow
    regs = sum(q >> (2*j) for j in range(6))
    memory = 4*overflow-regs
    return 42+30*g+(8*g-18)*q+4*regs+8*memory+overflow


def all_subsets(g):
    pos, neg = list(groups(g)), list(rows(g))
    for bits in product((False, True), repeat=len(neg)):
        yield pos+[row for row, take in zip(neg, bits) if take]


def adversarial():
    for g in (1, 2):
        f = list(instance(g))
        for j, row in enumerate(f):
            yield f[:j]
            yield f[:j]+f[j+1:]
            for alt in ([], row+[1], row[:-1], row[::-1], f[(j+1) % len(f)]):
                yield f[:j]+[alt]+f[j+1:]
            for k, x in enumerate(row):
                for y in (1, 2, -x, x-1, x+1, 2**31, -(2**63), 2**256):
                    if y and y != x:
                        yield f[:j]+[row[:k]+[y]+row[k+1:]]+f[j+1:]
        yield f+[[]]
        yield f+[[1 << 32768]]
        yield f[:g]+f[g:][::-1]
        yield f[:g]+[f[g]]*(len(f)-g)
        yield f[:g]+[f[g]]*(len(f)-g-1)
        yield f[::-1]


def domains(quick):
    yield "ordered", ordered(4 if quick else 5)
    yield "sparse", sparse(50 if quick else 500)
    yield "mutations", adversarial()
    yield "all-g1", all_subsets(1)
    if not quick:
        yield "all-g2", all_subsets(2)
    yield "g1-sequences", (list(groups(1))+[[-d] for d in ds]
                           for t in range(6) for ds in product(range(1, 5), repeat=t))


def fixtures():
    """Local ordinal substitutions, excluded from end-to-end counts.

    Jump over enormous prefixes. Retain all original comparison and carry
    operations. The resulting programs are tests, never solver entry points.
    """
    orig = assemble()
    def changed(code):
        return Program(code, orig.labels, orig.registers)
    count = 0
    # Start with the boundary group. Skip compact ordinals 8..2^29-4
    # in the negative loop while retaining one iteration before the boundary.
    offset = (1 << 31)-4
    block = [list(range(offset+4*i+1, offset+4*i+5)) for i in range(3)]
    short = orig.code.copy()
    short[2] = ("mov", "w", 2*offset+2)
    short[3] = ("mov", "rem", 0)
    short[orig.labels["one_extended"]-1] = ("mov", "b", (1 << 32)-13)
    def run_short():
        return changed(short)
    for d, e in product(range(4), repeat=2):
        row = exclusion([d]*8)+[-offset+3, -(offset+1+d), -(offset+5+e), -(offset+9+d)]
        for k in (None, 9, 10, 11):
            test = row.copy()
            if k is not None:
                test[k] = -test[k]
            result = interpret(encode(block+[test]), run_short, None, modulo_sub=True)
            assert result.direct == (k is None)
            if result.direct:
                assert result.answer
            count += 1
    # Verify all 256 rows in the flattened-tape loop, including cases
    # where advancing one digit changes its encoded length.
    for bits in (32, 62):
        off = (1 << (bits-1))-4
        long = orig.code.copy()
        long[2] = ("mov", "w", 2*off+2)
        if bits == 62:
            long[4] = ("jump", "extended")
            # With no compact leading group the first exclusion too
            # starts with an escape. Enter the tape pass after four groups.
            end = orig.labels["transition"]-3
            long[end] = ("eq", "test", "g", 4)
            long[end+1] = ("bnz", "test", "full_extended")
        def run_long():
            return changed(long)
        f = [[x+off if x > 0 else x-off for x in row] for row in instance(4)]
        result = interpret(encode(f), run_long, None, modulo_sub=True)
        assert result.direct and not result.answer
        count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    p = assemble()
    assert (HERE / "listing.txt").read_text() == "\n".join(p.listing())+"\n"
    flags = ["-std=c++17", "-Wconversion", "-Wsign-conversion", "-Werror", "-Wall", "-Wextra"]
    flags += ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as stream:
        exe = str(Path(tmp)/"product")
        subprocess.run([os.getenv("CXX", "g++"), *flags, str(HERE/"solver.cpp"), "-o", exe], check=True)
        native = bytearray()
        total = 0
        print("slots", len(p.code), "registers", len(p.registers))
        print("domain direct-SAT direct-UNSAT search-SAT search-UNSAT sha256-prefix")

        def record(data, line):
            stream.write(str(len(data)).encode()+b"\n"+data)
            native.extend(line)

        def verify(data, answer, path):
            result = execute(data)
            assert (result.answer, result.direct) == (answer, path is not None)
            assert fast(data) is path
            assert solve(data) is answer
            record(data, (b"SAT" if answer else b"UNSAT")+(b" D\n" if result.direct else b" S\n"))
            return result

        for name, domain in domains(args.quick):
            counts = [0]*4
            digest = hashlib.sha256()
            for f in domain:
                data = encode(f)
                answer, path = truth(f), criterion(f)
                result = verify(data, answer, path)
                if result.direct:
                    g = next((j for j,c in enumerate(f) if not c or c[0] < 0), len(f))
                    assert result.steps == charge(g, len(f)-g, answer, len(data))
                counts[2*int(not result.direct)+int(not answer)] += 1
                digest.update(len(data).to_bytes(8, "little")+data+bytes([answer, result.direct]))
            total += sum(counts)
            print(name, *counts, digest.hexdigest()[:16], flush=True)
        for raw in invalid():
            record(raw, b"INVALID\n")
        # Wider direct cases. Use the constructive criterion instead of
        # enumerating 2^(4g) assignments on these.
        extra = 0
        for g in range(1, 5 if args.quick else 9):
            omissions = (None, 0) if g != 4 or args.quick else [None, *range(256)]
            for drop in omissions:
                data = encode(instance(g, drop))
                sat = drop is not None
                result = verify(data, sat, sat)
                assert result.steps == charge(g, 4**g-int(sat), sat, len(data))
                extra += 1
        for g in (31, 32, 33, 128, 1024, 10000):
            row = exclusion([3]*g)
            data = encode([*groups(g), row, row])
            result = verify(data, True, True)
            assert result.steps == charge(g, 2, True, len(data))
            extra += 1
        stream.seek(0)
        got = subprocess.run([exe, "--batch"], stdin=stream, stdout=subprocess.PIPE, check=True)
        assert got.stdout == native
        print("assignment oracle", total, "constructive oracle", extra, "invalid", len(list(invalid())))
        print("ordinal fixtures", fixtures())


if __name__ == "__main__":
    main()
