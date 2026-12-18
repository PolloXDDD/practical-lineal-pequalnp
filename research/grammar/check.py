"""Cross-check both solvers, every certificate and independent assignment enumeration."""
import argparse
import hashlib
from itertools import product
import os
from pathlib import Path
import random
import subprocess
import tempfile

from .families import dimacs, mixed, occurrence_split, parity, frontier
from .solver import parse, solve
from .verify import verify

SEED = 787
HERE = Path(__file__).resolve().parent


def oracle(f):
    for bits in product((-1,1), repeat=f.variables):
        if all(any(x * bits[abs(x)-1] > 0 for x in c) for c in f.clauses):
            return True
    return False


def ordered(quick):
    rows = [row for width in range(3) for row in product((1,-1,2,-2),repeat=width)]
    for count in range(3 if quick else 4):
        for f in product(rows,repeat=count):
            yield f, None


def subsets(k):
    rows = [[i*s for i,s in enumerate(signs,1)] for signs in product((-1,1),repeat=k)]
    for bits in range(1 << len(rows)):
        yield [row for i,row in enumerate(rows) if bits >> i & 1], None


def random_cases(count):
    rng = random.Random(SEED)
    for i in range(count):
        k = rng.randint(1,7)
        f = [[rng.choice((-1,1))*rng.randint(1,k) for _ in range(rng.randint(1,6))]
             for _ in range(rng.randint(0,29))]
        yield f, None


def controls(quick):
    # Unit in the middle of the shortest conflicting implication path.
    yield [[-1,3],[-3],[1],[1,2],[-1,-2],[2,3],[-2,-3]], None
    yield [[1,-1,2,2],[-2,1],[1,1,1]], None
    yield [[10**1000],[-10**1000]], None
    for sat in [False,True]:
        for d in (3,4,7,10,100 if quick else 1000):
            yield mixed(d,sat), sat
        for h in (3,6,10 if quick else 14):
            yield frontier(h,sat), sat
        for d in (2,3,4 if quick else 8):
            yield parity(d,sat), sat
        # Every occurrence gets its own name, every name occurs ≤3 times.
        v = [[(1 if b >> i & 1 else -1)*(i+1) for i in range(3)] for b in range(8-int(sat))]
        yield occurrence_split(v), sat


def packed(answer):
    a = [str(answer.projected), str(answer.guards), str(answer.trials)]
    if answer.model is not None:
        return ("SAT " + " ".join(a + list(map(str,answer.model))) + "\n").encode()
    return ("UNSAT " + " ".join(a + [op+str(v) for op,v in answer.proof]) + "\n").encode()


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick",action="store_true")
    parser.add_argument("--sanitize",action="store_true")
    args = parser.parse_args()
    flags = ["-std=c++17","-Wall","-Wextra","-Werror","-Wconversion","-Wsign-conversion"]
    flags += ["-O1","-fsanitize=address,undefined","-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
    print("seed",SEED,"quick",args.quick,"sanitize",args.sanitize)
    print("domain SAT UNSAT unguarded guard-search max-stack digest")
    totals = [0]*4
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as records:
        exe = str(Path(tmp)/"grammar")
        subprocess.run([os.getenv("CXX","g++"),*flags,str(HERE/"solver.cpp"),"-o",exe],check=True)
        expected = bytearray()
        for label, cases in [
                ("ordered",ordered(args.quick)),
                ("full-width",subsets(3 if args.quick else 4)),
                ("random",random_cases(300 if args.quick else 5000)),
                ("controls",controls(args.quick))]:
            counts = [0]*4
            digest, peak = hashlib.sha256(), 0
            for rows, truth in cases:
                data = dimacs(rows)
                f = parse(data)
                a = solve(f)
                stat = verify(f,a.model,a.proof)
                sat = a.model is not None
                if truth is None:
                    truth = oracle(f)
                assert sat == truth, rows
                if a.guards:
                    assert (solve(f,certificate=False).model is not None) == truth
                assert stat.peak <= 4 + a.guards
                assert stat.leaves <= 4 * len(f.clauses) * a.trials
                if not a.guards:
                    assert a.trials == 1 and stat.visits <= 13*sum(map(len,f.clauses))
                peak = max(peak,stat.peak)
                counts[int(not sat)] += 1
                counts[2+int(bool(a.guards))] += 1
                packet = str(len(data)).encode()+b"\n"+data
                records.write(packet)
                line = packed(a)
                expected.extend(line)
                digest.update(packet+line)
            print(label,*counts,peak,digest.hexdigest(),flush=True)
            totals = [a+b for a,b in zip(totals,counts)]
        records.seek(0)
        p = subprocess.run([exe,"--batch"],stdin=records,stdout=subprocess.PIPE,check=True)
        assert p.stdout == expected
    bad = [[("i",0)], [("i",0),("i",1),("r",-1)], [("i",0),("i",2),("r",1)],
           [("i",0),("i",1),("r",1),("i",0)], [("r",0)], [("u",0)]]
    f = parse(dimacs([[1],[-1]]))
    for proof in bad:
        try:
            verify(f,None,proof)
        except ValueError:
            continue
        raise AssertionError(proof)
    print("total",*totals,"inputs",sum(totals[:2]),"bad proofs rejected",len(bad))
    print("PASS")


if __name__ == "__main__":
    main()
