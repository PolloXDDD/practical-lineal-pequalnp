"""Finite differential tests. Invoke with a compiled paths executable path."""
import argparse
import hashlib
import json
import random
import subprocess
from dataclasses import asdict
from itertools import combinations, islice, product

from reference.dimacs import Formula, parse

from .examples import (blocked, chain, conflicts, delayed, delayed_nodes, diamonds,
                       embed, encode, holes, padded_binary)
from .orders import samples
from .paths import Projection

SEED = 0x4D41544348


def brute(f: Formula) -> bool:
    """Direct semantic evaluation, independent of matching and propagation."""
    for values in product((False, True), repeat=f.variables):
        if all(any(values[abs(x) - 1] == (x > 0) for x in clause) for clause in f.clauses):
            return True
    return False


def verify_projection(f: Formula, s: Projection, target: bool) -> int:
    """Audit all root predicates by enumerating possible negative support sets."""
    k = f.variables
    # All variable subsets matchable to some of the clauses so far.
    possible = {0}
    for clause in f.clauses:
        possible |= {m | (1 << (abs(x) - 1)) for m in possible for x in clause}
    assert max(m.bit_count() for m in possible) == len(f.clauses) - len(s.roots)
    for i, lit in enumerate(s.pivot):
        if lit:
            assert lit in f.clauses[i] and s.owner[abs(lit)] == i

    shared = [i for i in range(1, k + 1) if s.shared[i]]
    matched = [i for i in range(1, k + 1) if s.owner[i] != -1]
    negative_sets = [{x for x, bit in zip(matched, values) if bit}
                     for values in product((0, 1), repeat=len(matched))]

    def witness(r, neg):
        if any(s.pin[x] > 0 for x in neg):
            return False
        for c in [r] + [s.owner[x] for x in neg]:
            if not any((-lit in neg if lit < 0 else
                        lit not in neg and (not s.shared[lit] or s.pin[lit] > 0))
                       for lit in s.clauses[c]):
                return False
        return True

    sat = False
    checks = 0
    for values in product((-1, 0, 1), repeat=len(shared)):
        for x, value in zip(shared, values):
            s.pin[x] = value
        all_roots = True
        for r in s.roots:
            ok, options, width = s.query(r)
            assert 0 <= width <= values.count(0)
            assert ok == any(witness(r, neg) for neg in negative_sets), (f, r, values)
            expected = set()
            if not ok:
                for x in shared:
                    if s.pin[x] == 0:
                        s.pin[x] = 1
                        if any(witness(r, neg) for neg in negative_sets):
                            expected.add(x)
                        s.pin[x] = 0
            assert len(options) == len(expected) and set(options) == expected, (f, r, values)
            all_roots &= ok
            checks += 1
        sat |= all_roots
    assert sat == target
    for x in shared:
        s.pin[x] = 0
    return checks


def dags(k):
    """All forward-edge DAGs on 0..k and one off-pivot positive incidence."""
    edges = list(combinations(range(k + 1), 2))
    for mask in range(1 << len(edges)):
        rows = [[]] + [[x] for x in range(1, k + 1)]
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                rows[u].append(-v)
        for c in range(k + 1):
            for x in range(1, k + 1):
                if x != c:
                    rows[c].append(x)
                    yield encode(rows[1:] + [rows[0]]), None
                    rows[c].pop()


def verify_dag(f: Formula, s: Projection, target: bool) -> int:
    """Independently enumerate all paths under every subset of disabled edges."""
    k = f.variables
    assert s.roots == [k] and not any(s.shared)
    assert s.pivot == [c[0] for c in f.clauses[:k]] + [0]
    assert f.clauses == s.clauses
    for mask in range(1 << k):
        for x in range(1, k + 1):
            s.pin[x] = mask >> (x - 1) & 1
        work = [(k, ())]
        reached, exits = set(), set()
        while work:
            c, path = work.pop()
            for lit in f.clauses[c]:
                if lit < 0 and not s.pin[-lit]:
                    reached.add(-lit)
                    work.append((s.owner[-lit], path + (-lit,)))
                elif lit > 0 and lit not in path:
                    exits.add(lit)
        entries, cycle = s.walk(k, exits=True)
        assert not cycle
        assert reached == {x for x, neg, _ in entries if neg}
        assert exits == {x for x, _, pos in entries if pos}
        if mask == 0:
            assert bool(exits) == target
    s.pin[:] = [0] * (k + 1)
    return 1 << k


def ordered_two():
    clauses = [c for width in range(3) for c in product((1, -1, 2, -2), repeat=width)]
    for size in range(5):
        for f in product(clauses, repeat=size):
            yield encode(f, 2), None


def subsets_three():
    clauses = [tuple(x for x in t if x) for t in product((0, 1, -1), (0, 2, -2), (0, 3, -3))
               if any(t)]
    for size in range(6):
        for f in combinations(clauses, size):
            yield encode(f, 3), None


def width_three():
    clauses = list(product((1, -1), (2, -2), (3, -3)))
    for size in range(9):
        for f in combinations(clauses, size):
            target = size != 8
            yield encode(f, 3), target
            yield encode(embed(3, list(f))), target


def random_cases(count):
    rng = random.Random(SEED)
    for i in range(count):
        k = rng.randint(3, 10)
        f = []
        for _ in range(rng.randint(1, k * 5)):
            if i % 2:
                ids = rng.sample(range(1, k + 1), 3)
            else:
                ids = [rng.randint(1, k) for _ in range(rng.randint(1, 6))]
            f.append(tuple(x * rng.choice((-1, 1)) for x in ids))
        yield encode(f, k), None


def row_cases():
    """All inter-row conflicts on three disjoint rows with two choices each."""
    rows = [(1, 2), (3, 4), (5, 6)]
    edges = [(x, y) for a, b in combinations(rows, 2) for x in a for y in b]
    selections = list(product(*rows))
    for mask in range(1 << len(edges)):
        bans = [pair for i, pair in enumerate(edges) if mask >> i & 1]
        target = any(all(x not in choice or y not in choice for x, y in bans)
                     for choice in selections)
        # Repeat one conflict with a fresh private pivot to test deduplication.
        yield encode(conflicts(rows, bans + bans[:1])), target


def specials():
    zeros = b"0" * 5000
    name = b"7" * 10000
    yield b"p cnf " + zeros + b"0 0", True
    yield b"p cnf 0 1\n0", False
    yield b"p cnf " + name + b" 2\n" + name + b" 0\n-" + name + b" 0\n", False
    yield b" \tc header\r\np cnf 3 3\n1 2\n c skip\n-3 0\v1\f0 -2 0", True
    for k in (1, 2, 8, 5000):
        for v in (False, True):
            yield encode(chain(k, sat=v)), v
    for k in (2, 4, 16, 512):
        for v in (False, True):
            yield encode(padded_binary(k, sat=v)), v
    for k in (2, 3, 17, 1024, 65536):
        for v in (False, True):
            yield encode(blocked(k, sat=v)), v


def ordered_families(exe, limit):
    cases = [(p, sat, early) for p in range(limit + 1)
             for sat, early in product((False, True), repeat=2)]
    for p, sat, early in cases:
        frame = encode(delayed(p, sat=sat, early=early))
        py = Projection(parse(frame))
        assert py.decide() == sat
        expected = delayed_nodes(p, sat=sat, early=early)
        assert py.stats.nodes == expected and py.stats.components == 1
        assert py.stats.roots == 4 * p + 8 - int(sat)
        assert py.stats.contested == 3 * p + 3
        if not early:
            assert py.stats.depth == 3 * p + 1
        if p <= 2:
            assert brute(parse(frame)) == sat
        other, = batch(exe, [frame])
        assert other == {"sat": sat, **asdict(py.stats)}
        print("delayed", p, int(sat), int(early), len(frame), expected, py.stats.walk_literals)
    return len(cases)


def structured(exe, quick):
    count = 0

    def check(frame, sat, expected):
        nonlocal count
        other, = batch(exe, [frame])
        solver = Projection(parse(frame))
        assert solver.decide() == sat and not any(solver.pin)
        assert other == {"sat": sat, **asdict(solver.stats)}
        assert all(other[k] == v for k, v in expected.items()), (expected, other)
        count += 1

    for b in ((2, 6) if quick else (2, 3, 7, 512)):
        for sat in (False, True):
            check(encode(holes(b, sat=sat)), sat,
                  dict(resource_sat=int(sat), resource_unsat=int(not sat), nodes=0))
    for b in ((2,) if quick else (2, 3)):
        for frame, expected in samples(b):
            check(frame, False, dict(resource_open=1, **expected))
    for b in ((2,) if quick else (2, 3, 4, 5)):
        for sat in (False, True):
            expected = 9 * b + 2 if sat else 66 * 2**b - 69
            check(encode(diamonds(b, sat=sat)), sat,
                  dict(resource_open=1, nodes=expected))
    print("resource-examples", count)
    return count


def batch(exe, frames):
    payload = b"".join(str(len(frame)).encode() + b"\n" + frame for frame in frames)
    output = subprocess.run([exe, "--batch"], input=payload, stdout=subprocess.PIPE, check=True)
    lines = output.stdout.splitlines()
    assert len(lines) == len(frames)
    return [json.loads(line) for line in lines]


def run(name, cases, exe, *, audit=None):
    tally = dict(cases=0, sat=0, unsat=0, predicates=0, binary=0, branched=0,
                 max_depth=0, max_nodes=0, resource_sat=0, resource_unsat=0, resource_open=0)
    sha = hashlib.sha256()
    while chunk := list(islice(cases, 512)):
        data = [frame for frame, _ in chunk]
        cpp = batch(exe, data)
        for (frame, known), other in zip(chunk, cpp):
            formula = parse(frame)
            target = brute(formula) if known is None else known
            solver = Projection(formula)
            sat = solver.decide()
            py = {"sat": sat, **asdict(solver.stats)}
            assert py == other and sat == target, (frame, py, other, target)
            assert not any(solver.pin)
            if audit:
                tally["predicates"] += audit(formula, solver, target)
            tally["cases"] += 1
            tally["sat" if sat else "unsat"] += 1
            tally["binary"] += int(py["binary"] > 0)
            tally["branched"] += int(py["branches"] > 0)
            for key in ("resource_sat", "resource_unsat", "resource_open"):
                tally[key] += py[key]
            tally["max_depth"] = max(tally["max_depth"], py["depth"])
            tally["max_nodes"] = max(tally["max_nodes"], py["nodes"])
            sha.update(frame)
            sha.update(json.dumps(py, sort_keys=True).encode())
    print(name, json.dumps(tally, sort_keys=True), sha.hexdigest(), flush=True)
    return tally["cases"]


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("exe")
    cli.add_argument("--quick", action="store_true")
    args = cli.parse_args()
    total = 0
    if not args.quick:
        total += run("rows", row_cases(), args.exe)
        total += run("ordered-two", ordered_two(), args.exe)
        total += run("subsets-three", subsets_three(), args.exe, audit=verify_projection)
    total += run("width-three", width_three(), args.exe, audit=verify_projection)
    total += run(f"random-{SEED:x}", random_cases(128 if args.quick else 10000), args.exe)
    total += run("dags", dags(3 if args.quick else 4), args.exe, audit=verify_dag)
    total += run("special", specials(), args.exe)
    total += structured(args.exe, args.quick)
    total += ordered_families(args.exe, 3 if args.quick else 6)
    print("verified", total)


if __name__ == "__main__":
    main()
