"""Test acyclic extension gates and exact tree proofs on doubled cycles."""
from hashlib import sha256
from itertools import product
import random
from .check import oracle
from .families import dimacs, parity
from .ring import compile_ring, verify_er, expand
from .solver import parse


def emit(wires, labels, bias, rng):
    f = []
    for i, x in enumerate(wires):
        y = wires[(i+1)%len(wires)]
        z = labels[i%len(labels)]
        group = [[-v if b >> j & 1 else v for j,v in enumerate((x,y,z))]
                 for b in range(8) if b.bit_count()%2 != bias[i]]
        rng.shuffle(group)
        f.extend(group)
    return f


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    rng = random.Random(9061)
    digest = sha256()
    counts = [0,0]
    for d in (2,3,4):
        for bias in product((0,1),repeat=2*d):
            for labels in [[2*d+1]*d, list(range(2*d+1,3*d+1))]:
                wires = list(range(1,2*d+1))
                rng.shuffle(wires)
                data = dimacs(emit(wires,labels,bias,rng))
                f = parse(data)
                c = compile_ring(f)
                stats = verify_er(f,c)
                sat = c.model is not None
                assert sat == (sum(bias)%2 == 0)
                if d <= 3:
                    assert sat == oracle(f)
                if not sat:
                    assert len(c.gates)==3*d and stats.leaves <= 1024*d and stats.width <= 11
                digest.update(data + repr(c).encode())
                counts[int(not sat)] += 1
    print("seed 9061 SAT UNSAT digest")
    print(*counts,digest.hexdigest())
    print("d SAT/UNSAT bytes gates leaves resolutions width expanded-literals stack")
    for d in (2,4,8,12,32,128,512):
        for sat in (True,False):
            data = dimacs(parity(d,sat))
            f = parse(data)
            c = compile_ring(f)
            stats = verify_er(f,c)
            assert (c.model is not None) == sat
            print(d,"SAT" if sat else "UNSAT",len(data),len(c.gates),stats.leaves,
                  stats.resolutions,stats.width,stats.symbols,stats.peak,flush=True)
    rows = parity(2)
    for bad in [rows[:-1], rows[:1]+rows, [rows[1]]+rows[1:], [[1,1,3]]+rows[1:]]:
        assert compile_ring(parse(dimacs(bad))) is None
    f = parse(dimacs(rows))
    for gate in [(0,1),(1,f.variables+1),(-2,-(f.variables+2))]:
        try:
            expand(f,[gate])
        except ValueError:
            continue
        raise AssertionError(gate)
    print("PASS")


if __name__ == "__main__":
    main()
