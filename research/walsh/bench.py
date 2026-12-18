"""Reproducible paired scalability records. Optional native and Python wall times."""
from argparse import ArgumentParser
import csv
import hashlib
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
import time
from .families import grid, clique, biased
from .solver import solve
from ..word.format import encode


def records():
    for d in [16,31,32,33,128,2048]:
        for sat in (True, False):
            yield "unary", d, biased(d-int(not sat),int(not sat)), int(not sat)
    for m in (2,3,4,8,16,32,48):
        for sat in (True,False):
            yield "grid", m, grid(m,sat), int(not sat)
    for k in (3,4,8,16,32,64):
        for sat in (True,False):
            yield "clique", k, clique(k,sat), 0 if sat else k-2


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser()
    parser.add_argument("--timing",type=int,default=0)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(["family","parameter","bytes","minimum","modulus","variables","peak_rank",
                     "terms_emitted","contexts","sha256"] +
                    (["python_ms","cpp_process_ms"] if args.timing else []))
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"solver")
        subprocess.run([os.getenv("CXX","g++"),"-std=c++17","-O3",
                        str(Path(__file__).with_name("solver.cpp")),"-o",exe],check=True)
        for family, k, formula, expected in records():
            data = encode(formula)
            packet = str(len(data)).encode() + b"\n" + data
            py, cpp = [], []
            for _ in range(max(args.timing,1)):
                before = time.perf_counter_ns()
                ans, r = solve(data)
                mid = time.perf_counter_ns()
                out = subprocess.run([exe,"--batch"],input=packet,stdout=subprocess.PIPE,check=True)
                after = time.perf_counter_ns()
                py.append((mid-before)/1e6)
                cpp.append((after-mid)/1e6)
                assert ans == (expected == 0) and r.minimum == expected
                assert out.stdout.decode() == f"{'SAT' if ans else 'UNSAT'} {r.line()}\n"
                if family != "unary":
                    assert r.peak_rank <= 1 and r.contexts <= 2*r.pivots
            writer.writerow([family,k,len(data),r.minimum,r.modulus,r.pivots,r.peak_rank,
                             r.generated,r.contexts,hashlib.sha256(data).hexdigest()] +
                            ([f"{median(py):.3f}",f"{median(cpp):.3f}"] if args.timing else []))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
