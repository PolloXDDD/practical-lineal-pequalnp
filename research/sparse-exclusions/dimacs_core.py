"""Experimental raw ASCII DIMACS adapter for the sparse-exclusion kernel.

Each input variable is treated as one Boolean block; no hidden partition,
preordered clauses, external SAT solver or giant integer variable names.
The adapter is exact where the normalized kernel decides, otherwise UNKNOWN.
The Python parser/sorter/hash tables are not a 2n+10 instruction listing.
"""
from itertools import product
from pathlib import Path
from random import Random
import argparse

from check import solve
from affine_core import solve_affine
from leaf_core import leaf_core, lifted_cycle, profile, two_sat_core


def normalize(raw):
    if not raw.isascii():
        raise ValueError("non-ASCII input")
    header = None
    names = {}
    groups = {}
    clause = {}
    tautology = False
    ongoing = False
    completed = 0
    for line in raw.split(b"\n"):
        fields = line.split()
        if not fields or fields[0].startswith(b"c"):
            continue
        if header is None:
            if (len(fields) != 4 or fields[:2] != [b"p", b"cnf"]
                    or not all(f.isdigit() for f in fields[2:])):
                raise ValueError("invalid DIMACS header")
            header = tuple(f.lstrip(b"0") or b"0" for f in fields[2:])
            continue
        for token in fields:
            if token == b"0":
                completed += 1
                if not tautology:
                    scope = tuple(sorted(clause))
                    groups.setdefault(scope, set()).add(tuple(clause[x] for x in scope))
                clause.clear()
                tautology = ongoing = False
                continue
            ongoing = True
            negative = token.startswith(b"-")
            name = token[1:] if negative else token
            if (not name.isdigit() or name.startswith(b"0") or
                    (len(name), name) > (len(header[0]), header[0])):
                raise ValueError("invalid literal or variable beyond the header maximum")
            x = names.setdefault(name, len(names))
            value = int(negative)  # value making this signed literal false
            prior = clause.setdefault(x, value)
            tautology |= prior != value
    if header is None or ongoing or str(completed).encode() != header[1]:
        raise ValueError("missing header, unterminated clause or wrong clause count")
    return [1] * len(names), list(groups.items())


def decide(raw):
    width, factors = normalize(raw)
    residual, _ = leaf_core(width, factors)
    answer = two_sat_core(width, residual)
    if answer is not None:
        return answer
    answer = solve_affine(residual, project=True)
    return solve(width, residual, fibers=True) if answer is None else answer


def print_dimacs(ids, clauses, comments=True):
    def literal(v):
        var, neg = v
        return (b"-" if neg else b"") + ids[var]

    header = b"p cnf " + max(ids, key=lambda x: (len(x), x))
    header += b" " + str(len(clauses)).encode() + b"\n"
    payload = b"\n".join(b" ".join([*(literal(v) for v in clause), b"0"])
                         for clause in clauses)
    return (b"\tcomment: raw literal order is arbitrary\r\n" if comments else b"") + header + payload


def randomize(width, factors, seed, remove=None):
    rng = Random(seed)
    permutation = list(range(1, len(width) + 1))
    rng.shuffle(permutation)
    ids = [str(x).encode() + b"0" * 1024 for x in permutation]
    clauses = []
    for i, (scope, rows) in enumerate(factors):
        for row in rows:
            if remove == (i, row):
                continue
            clause = list(zip(scope, row))
            rng.shuffle(clause)
            clauses.append(clause)
    rng.shuffle(clauses)
    clauses.extend(clauses[:13])
    clauses.append([(0, 0), (0, 1)])  # ignored tautology
    return print_dimacs(ids, clauses)


def parity_ring(n, opposite):
    assert n >= 6 and n % 3 == 0
    return [((i, (i + 1) % n, (i + 2) % n),
             [row for row in product((0, 1), repeat=3)
              if (sum(row) & 1) != int(opposite and i == 0)])
            for i in range(n)]


def check():
    rng = Random(20261218)
    decided_count = 0
    for i in range(4096):
        n = 5
        # Independent oracle evaluates the original disjunctions, before
        # tautology removal, signed-literal deduplication or grouping.
        clauses = [[(rng.randrange(n), rng.randrange(2))
                    for _ in range(rng.randrange(1 if i % 2 else 0, 6))]
                   for _ in range(rng.randrange(10))]
        ids = [str(10**40 * (x+1)).encode() for x in range(n)]
        raw = print_dimacs(ids, clauses, comments=bool(i % 2))
        exact = any(all(any(a[x] != neg for x, neg in clause)
                        for clause in clauses)
                    for a in product((0, 1), repeat=n))
        answer = decide(raw)
        if answer is not None:
            assert answer == exact
            decided_count += 1
        width, factors = normalize(raw)
        from check import brute
        assert brute(width, factors) == exact

    invalid = (b"", b"p cnf 1 1\n1", b"p cnf 1 1\n01 0",
               b"p cnf 1 1\n2 0", b"p cnf 1 1\n-0 0",
               b"p cnf 1 1\n0 0", b"p cnf 1 1\n1 0\xff",
               b"p cnf 0 1\n0\n p cnf 0 0")
    for bad in invalid:
        try:
            normalize(bad)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid: {bad!r}")
    assert decide(b"p cnf 0001 0000\n") is True
    assert decide(b"p cnf 0000 0001\n0\n") is False
    assert decide(b"p cnf 2 1\n1\n c in a continued clause\n-2 0") is True

    print(f"4096 raw differential inputs, {decided_count} decided; "
          "all normalizations checked; 8 invalid inputs rejected")
    for n, remove in ((32, None), (33, None), (33, (0, (0, 0, 0, 0, 0, 0)))):
        factors = lifted_cycle(n, 4)
        raw = randomize([1]*(5*n), factors, 20261218, remove)
        width, normalized = normalize(raw)
        core, _ = leaf_core(width, normalized)
        answer = decide(raw)
        assert answer == (n % 2 == 0 or remove is not None)
        print(f"lifted {n}, omission {remove is not None}: {len(raw)} bytes, "
              f"{profile(normalized)} -> {profile(core)}; {answer}")

    for n in (6, 12, 96):
        for opposite in (False, True):
            factors = parity_ring(n, opposite)
            if n <= 12:
                assert brute([1]*n, factors) == (not opposite)
            raw = randomize([1]*n, factors, 20261218)
            width, normalized = normalize(raw)
            core, _ = leaf_core(width, normalized)
            assert profile(core) == profile(normalized)
            assert two_sat_core(width, core) is None
            assert decide(raw) == (not opposite)
            print(f"parity {n}, opposite {opposite}: {profile(core)}; affine decides {not opposite}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dimacs", nargs="?", type=Path)
    addr = p.parse_args().dimacs
    if addr is None:
        check()
    else:
        decision = decide(addr.read_bytes())
        print("UNKNOWN" if decision is None else ("SAT" if decision else "UNSAT"))
