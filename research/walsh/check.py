"""Check both SAT decisions, exact optima, and residues at every intermediate pivot."""
import argparse
from collections import Counter
import hashlib
import itertools
import os
from pathlib import Path
import random
import subprocess
import tempfile

from .families import biased, clique, grid
from .solver import project, solve, lift
from ..word.check import invalid, ordered, sparse
from ..word.format import encode

HERE = Path(__file__).resolve().parent
SEED = 128031


def truth(f):
    names = list(dict.fromkeys(abs(x) for c in f for x in c))
    rows = {}
    for a in itertools.product(range(2), repeat=len(names)):
        true = {v if b else -v for v, b in zip(names,a)}
        rows[a] = sum(true.isdisjoint(c) for c in f)
    return rows


class Audit:
    def __init__(self, rows):
        self.rows = rows
        self.verified = 0

    def __call__(self, i, order, constant, buckets, modulus):
        if i == 0:
            self.rows = {tuple(a[v-1] for v in order): cost for a,cost in self.rows.items()}
        else:
            smaller = {}
            for row,cost in self.rows.items():
                suffix = row[1:]
                smaller[suffix] = min(smaller.get(suffix,cost),cost)
            self.rows = smaller
        # Compare every value of the residual spectrum with exact min-marginals.
        assert sum(self.rows.values()) * 8 == constant * len(self.rows)
        for bits, cost in self.rows.items():
            value = constant
            for j in range(i,len(order)):
                for tail,coeff in buckets[j]:
                    negative = bits[j-i] + sum(bits[x-i] for x in tail)
                    value += -coeff if negative & 1 else coeff
            assert (value - 8 * cost) % modulus == 0
            self.verified += 1


def random_cases(n):
    rng = random.Random(SEED)
    for _ in range(n):
        k = rng.randrange(2,9)
        yield [[v*rng.choice((1,-1)) for v in rng.sample(range(1,k+1), rng.randint(1,min(3,k)))]
               for _ in range(rng.randint(1,5*k))]


def classes(quick):
    yield "ordered", ordered(4 if quick else 5), True
    yield "sparse", sparse(40 if quick else 400), False
    yield "random", random_cases(150 if quick else 3200), True
    yield "polarity", (biased(p,d-p) for d in range(1,66) for p in range(d+1)), True
    yield "small-grid", [grid(2,a) for a in (True,False)], True
    yield "small-clique", [clique(3,a) for a in (True,False)], True
    yield "caps", [
        [[v, a, b] for v in range(1,8) for a,b in itertools.combinations(range(1,8),2) if v not in (a,b)],
        [[1,2,3,4]], [[1,2,3],[-2,4,5],[3,4,5],[1,2,4],[-1,2,3],[-1,-2,-4]],
        [[1,2],[1,3],[1,4],[1,5],[1,6]] + [[v] for v in range(2,7) for _ in range(5)],
    ], True


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    flags = ["-std=c++17","-Wall","-Wextra","-Werror","-Wconversion","-Wsign-conversion"]
    flags += (["-O1","-fsanitize=address,undefined","-fno-sanitize-recover=all"]
              if args.sanitize else ["-O3"])
    print("seed", SEED)
    checks = 0
    for d in range(32):
        for p in range(d+1):
            n = d-p
            for delta in range(-n,p+1):
                assert lift((4*delta)%128,p,n,128) == 4*delta
                checks += 1
    assert (4*32)%128 == 0 and project(encode(biased(32,0))).modulus == 256
    print("signed lift", checks, "sharp raw ambiguity 0/32")
    promoted = Counter()
    total, projections, checked, bad = 0, 0, 0, 0
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as records:
        exe = str(Path(tmp)/"solver")
        subprocess.run([os.getenv("CXX","g++"),*flags,str(HERE/"solver.cpp"),"-o",exe],check=True)
        expected = bytearray()
        print("domain projected-SAT projected-UNSAT fallback-SAT fallback-UNSAT verified-states digest")
        for label, formulas, deep in classes(args.quick):
            counts, digest, audited = [0]*4, hashlib.sha256(), 0
            for f in formulas:
                data = encode(f)
                rows = truth(f)
                optimum = min(rows.values())
                answer, r = solve(data)
                assert answer == (optimum == 0), (f, r)
                if r.minimum >= 0:
                    assert r.minimum == optimum, (f, r, optimum)
                if deep and (label != "ordered" or len(data) <= 16):
                    audit = Audit(rows)
                    assert project(data, audit) == r
                    audited += audit.verified
                packet = str(len(data)).encode() + b"\n" + data
                out = f"{'SAT' if answer else 'UNSAT'} {r.line()}\n".encode()
                records.write(packet)
                expected.extend(out)
                digest.update(packet+out)
                counts[2*int(r.minimum<0)+int(not answer)] += 1
                promoted[r.reason] += 1
            checked += audited
            total += sum(counts)
            projections += sum(counts[:2])
            print(label,*counts,audited,digest.hexdigest(),flush=True)
        for data in invalid():
            records.write(str(len(data)).encode() + b"\n" + data)
            expected.extend(b"INVALID\n")
            bad += 1
        records.seek(0)
        out = subprocess.run([exe,"--batch"],stdin=records,stdout=subprocess.PIPE,check=True).stdout
        if out != expected:
            for i,(a,b) in enumerate(zip(out.splitlines(),expected.splitlines())):
                if a != b:
                    raise AssertionError((i,a,b))
            raise AssertionError("length mismatch")
    print("reasons",sorted(promoted.items()))
    print("total",total,"projected",projections,"invalid",bad,"audited",checked)
    print("PASS")


if __name__ == "__main__":
    main()
