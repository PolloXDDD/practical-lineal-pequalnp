"""Differential tests for gauss.py and gauss.cpp. Run as a module from the root."""

from __future__ import annotations

import argparse
import hashlib
import itertools as it
import os
import random
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from reference.dimacs import Formula, parse
from reference.families import encode

from .check_obstruction import SEED, check_deletions, columns, violated
from .family import Network, sample_instance
from .gauss import Quadratic, count, extract, residual_groups

HERE = Path(__file__).resolve().parent


def truth(f: Formula) -> int:
    """The independent oracle knows no gates. Count all total assignments."""
    k, clauses = f
    return sum(all(any(((x >> (abs(v) - 1)) & 1) == (v > 0) for v in c)
                   for c in clauses) for x in range(1 << k))


def quadratic_tests() -> None:
    cases = 0
    for d in range(5):
        terms = [(1 << i, 1 << j) for i in range(d + 1) for j in range(i + 1) if i != j or not i]
        for flags in it.product([0, 1], repeat=len(terms)):
            products = [ab for ab, used in zip(terms, flags) if used]
            q = Quadratic(d)
            for a, b in products:
                q.add_product(a, b)
            expected = sum((-1) ** sum(bool(t & a) and bool(t & b) for a, b in products)
                           for t in range(1, 1 << (d+1), 2))
            assert q.character_sum() == expected
            cases += 1
    rng = random.Random(SEED)
    for d in range(1, 10):
        for _ in range(50):
            products = [(rng.getrandbits(d+1), rng.getrandbits(d+1)) for _ in range(d+1)]
            q = Quadratic(d)
            for a, b in products:
                q.add_product(a, b)
            expected = sum((-1) ** (sum((t & a).bit_count() * (t & b).bit_count()
                                         for a, b in products) % 2)
                           for t in range(1, 1 << (d+1), 2))
            assert q.character_sum() == expected
    print(f"all quadratics through d=4: {cases}, random affine products: 450")


def subsets(widths):
    cs = [tuple(i*s for i, s in zip(support, signs))
          for w in widths for support in it.combinations(range(1, 4), w)
          for signs in it.product((-1, 1), repeat=w)]
    for mask in range(1 << len(cs)):
        yield encode(3, [c for i, c in enumerate(cs) if mask >> i & 1]), None


def and_gate(a, b, z):
    return [[a, -z], [b, -z], [-a, -b, z]]


def xor_gate(a, b, z):
    return [[a, b, -z], [a, -b, z], [-a, b, z], [-a, -b, -z]]


def scrambled(k, clauses, rng):
    names = rng.sample(range(1, k+1), k)
    change = [0] + [rng.choice((-1, 1))*i for i in names]
    out = []
    for c in clauses:
        row = [change[abs(v)] * (1 if v > 0 else -1) for v in c]
        rng.shuffle(row)
        out.append(row)
    rng.shuffle(out)
    return encode(k, out)


def random_cnfs(samples):
    rng = random.Random(SEED)
    for _ in range(samples):
        k = rng.randrange(1, 10)
        cs = []

        def literal():
            return rng.randrange(1, k+1) * rng.choice((-1, 1))

        for _ in range(rng.randrange(1, 10)):
            option = rng.randrange(6)
            if option < 3:
                cs.extend((and_gate if option else xor_gate)(literal(), literal(), literal()))
            else:
                cs.append([literal() for _ in range(rng.randrange(1, 7))])
        yield scrambled(k, cs, rng), None


def wide():
    yield b'p cnf 0 0', 1
    yield b'p cnf 0 1\n0', 0
    large = b'9' * 5000
    yield b'p cnf '+large+b' 2\n'+large+b' -2 0 2 0', 1
    for k in [63, 64, 65, 129, 130]:
        yield encode(k, [[i, -i] for i in range(1, k + 1)]), 1 << k
        yield encode(k, [list(range(1, k + 1))]), (1 << k) - 1
    q = 70
    forced = [c for z in range(3, q+3) for c in and_gate(1, 2, z)+[[z]]]
    yield encode(q + 2, forced), 1
    cs = [c for j in range(q) for c in and_gate(3*j+1, 3*j+2, 3*j+3)]
    yield encode(3*q, cs), 1 << (2*q)
    acc = 3
    for i in range(1, q):
        cs.extend(xor_gate(acc, 3*i+3, 3*q+i))
        acc = 3*q+i
    for bit in [0, 1]:
        result = (1 << (2*q-1)) + (-1)**bit * (1 << (q-1))
        yield encode(acc, cs + [[acc if bit else -acc]]), result


def ladder(q, sat):
    """All gates are recognized, but 2^q masks survive on either outcome."""
    cs = []
    for i in range(q):
        t, x, z = 3*i+1, 3*i+2, 3*i+3
        cs.extend(and_gate(t, x, z))
        cs.extend([[x, z], [-x, -z]])
        if i:
            cs.extend([[t, 3-t], [-t, t-3]])
    y = 5 if sat else -5
    cs.extend([[2, -y], [-2, y]])
    return encode(3*q, cs)


def ladders(quick):
    for q in range(2, 8 if quick else 13):
        for sat in [False, True]:
            data = ladder(q, sat)
            f = parse(data)
            r = count(f)
            assert (r.method, r.free, r.mask_dimension, r.residual) == ("gauss", q, q, 0)
            if q <= 4:
                assert truth(f) == sat
            yield data, int(sat)


def many_faults(net, omitted):
    """Enumerate all primary inputs and every possible output of each damaged gate."""
    k = net.instance.code.size + 3
    inputs = columns(k)
    universe = (1 << (1 << k)) - 1
    damaged = sorted({net.owner[i] for i in omitted if net.gates[net.owner[i]].out is not None})
    total = 0
    for fault in it.product([0, 1], repeat=len(damaged)):
        flip = {i for i, v in zip(damaged, fault) if v}
        wires = inputs.copy()
        for i, gate in enumerate(net.gates):
            if gate.out is None:
                continue
            a, b = wires[gate.a], wires[gate.b]
            y = a ^ b if gate.op == "xor" else a & b
            wires.append(y ^ universe if i in flip else y)
        accepted = universe
        for j, clause in enumerate(net.clauses):
            if j not in omitted:
                accepted &= ~violated(clause, wires, universe)
        total += accepted.bit_count()
    return total


def damaged(quick):
    rng = random.Random(SEED)
    net = Network(sample_instance(10, SEED))
    sizes = check_deletions(net, False)

    def case(omitted, expected):
        clauses = [c for i,c in enumerate(net.clauses) if i not in omitted]
        data = scrambled(net.size, clauses, rng)
        f = parse(data)
        mult = 1 << (net.size - f.variables)
        assert expected % mult == 0
        return data, expected // mult, len(omitted)

    yield case(set(), 0)
    for i in range(len(net.clauses)):
        if not quick or i % 31 == 0:
            yield case({i}, sizes[i])
    for d in range(2, 5):
        for _ in range(2 if quick else 12):
            omitted = set(rng.sample(range(len(net.clauses)), d))
            models = many_faults(net, omitted)
            assert models > 0
            yield case(omitted, models)


def larger():
    rng = random.Random(SEED)
    for length in [20, 30, 40, 60]:
        instance = sample_instance(length, SEED)
        net = Network(instance)
        yield scrambled(net.size, net.clauses, rng), 0, 0
        # Delete the final forbidden (1,1) pair. The t bit is then fixed.
        yield scrambled(net.size, net.clauses[:-1], rng), 1 << (instance.code.dim + 2), 1


def verify(binary, work, name, records):
    stats = Counter()
    digest = hashlib.sha256()
    wanted = []
    with (work / 'cases').open('wb') as stream:
        for data, expected, *d in records:
            f = parse(data)
            r = count(f)
            if expected is None:
                expected = truth(f)
            assert expected == r.models, (data, r, expected)
            if d:
                groups = residual_groups(extract(f).rest)
                assert r.mask_dimension <= 1 + 2*d[0]
                assert sum(len(g).bit_length() for g in groups) <= 2*d[0]
                assert r.method == "gauss"
            stats[r.method] += 1
            stats["sat" if r.models else "unsat"] += 1
            packet = str(len(data)).encode() + b'\n' + data
            stream.write(packet)
            report = r.report().encode()
            wanted.append(report)
            digest.update(packet + report + b'\n')
    with (work / 'cases').open('rb') as stream:
        out = subprocess.run([binary, '--batch'], stdin=stream, stdout=subprocess.PIPE, check=True)
    for i, (a,b) in enumerate(it.zip_longest(wanted, out.stdout.splitlines())):
        assert a == b, (name, i, a, b)
    print(name, len(wanted), dict(sorted(stats.items())), digest.hexdigest(), flush=True)


def main():
    if not __debug__:
        raise RuntimeError('assertions are required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true')
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    print(f'seed={SEED}, quick={args.quick}, sanitize={args.sanitize}')
    flags = ['-std=c++20', '-Wall', '-Wextra', '-Wconversion', '-Wsign-conversion',
             '-Wshadow', '-Werror']
    flags += (['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer',
               '-fno-sanitize-recover=all'] if args.sanitize else ['-O2'])
    quadratic_tests()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        binary = work / 'gauss'
        subprocess.run([os.environ.get('CXX', 'c++'), *flags, HERE/'gauss.cpp',
                        '-o', binary], check=True)
        for data, status, answer in [(b'p cnf 0 0', 0, b'SAT'), (b'p cnf 0 1\n0', 0, b'UNSAT'),
                                     (b'p cnf 2 1\n-0', 2, b'')]:
            run = subprocess.run([binary], input=data, capture_output=True)
            assert (run.returncode, run.stdout.strip()) == (status, answer)
        verify(binary, work, 'wide', wide())
        if not args.quick:
            verify(binary, work, 'subsets_1_3', subsets((1,3)))
            verify(binary, work, 'subsets_2', subsets((2,)))
        verify(binary, work, 'mixed', random_cnfs(200 if args.quick else 3000))
        verify(binary, work, 'ladder', ladders(args.quick))
        verify(binary, work, 'damaged', damaged(args.quick))
        if not args.quick:
            verify(binary, work, 'larger', larger())
    print('passed')


if __name__ == '__main__':
    main()
