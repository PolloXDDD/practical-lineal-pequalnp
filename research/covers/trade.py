"""Generate parity-trade CNF pairs and check the overlap theorem.

Identifiers are positive integers. A positive literal means the variable is
true. Bit h of a column mask corresponds to core clause h (zero-based).
No third-party modules and no SAT solver are used.
"""
from __future__ import annotations

import argparse
from itertools import combinations
from math import comb
from typing import Iterable

Clause = tuple[int, ...]
Formula = tuple[Clause, ...]


def columns(r: int, parity: int) -> dict[int, int]:
    """Subset bit mask -> DIMACS name. All names have the same byte length."""
    k = 1 << (r - 1)
    first = 10 ** len(str(k - 1)) if k > 9 else 1
    return {t: first + (t >> 1) for t in range(1 << r)
            if t.bit_count() % 2 == parity}


def paired(r: int) -> tuple[Formula, Formula]:
    """Pair of labeled formulas. The first has exactly one model on used names."""
    if r < 2:
        raise ValueError("r must be at least 2")
    full = (1 << r) - 1
    sat, unsat = columns(r, r % 2), columns(r, 1 - r % 2)
    fs = []
    for col in sat, unsat:
        fs.append([tuple(x for t, x in col.items() if t >> h & 1)
                   for h in range(r)])
    for h in range(r - 1, 0, -1):
        high = full ^ ((2 << h) - 1)
        bit = 1 << h
        good = [t for t in sat if t & high == high and t & bit]
        bad = [t for t in sat if t & high == high and not t & bit]
        guard = tuple(x for t, x in sat.items() if t & high != high)
        # At the penultimate level prioritize one witness in each half.
        # At the final level release a single inactive variable on each side.
        left = right = guard
        if h == 1 and r >= 3:
            left = tuple(x for x in guard if x != release_left)
            right = tuple(x for x in guard if x != release_right)
        if h == 2:
            release_left = sat[bad[0]]
            release_right = unsat[good[0] ^ bit]
        for t in good:
            for u in bad:
                extra = ()
                if h == 2:
                    if t != good[0]:
                        extra = (good[0],)
                    elif u != bad[0]:
                        extra = (bad[0],)
                fs[0].append((-sat[t], -sat[u]) + left
                             + tuple(sat[a] for a in extra))
                fs[1].append((-unsat[t ^ bit], -unsat[u ^ bit]) + right
                             + tuple(unsat[a ^ bit] for a in extra))
    return tuple(fs[0]), tuple(fs[1])


def encode(f: Formula) -> str:
    names = {abs(x) for c in f for x in c}
    return f"p cnf {max(names)} {len(f)}\n" + "".join(
        " ".join(map(str, c)) + " 0\n" for c in f)


def truth(f: Formula) -> list[int]:
    """Independent exhaustive evaluation on the occurring names."""
    names = sorted({abs(x) for c in f for x in c})
    pos = {x: j for j, x in enumerate(names)}
    return [a for a in range(1 << len(names)) if
            all(any(bool(a >> pos[abs(x)] & 1) == (x > 0) for x in c)
                for c in f)]


def cubes(f: Formula) -> tuple[tuple[int, int], ...]:
    """Masks of coordinates fixed to 0 and 1 by falsifying each clause."""
    names = sorted({abs(x) for c in f for x in c})
    flag = {x: 1 << j for j, x in enumerate(names)}
    ret = []
    for c in f:
        zero, one = 0, 0
        for x in c:
            if x > 0:
                zero |= flag[x]
            else:
                one |= flag[-x]
        ret.append((zero, one))
    return tuple(ret)


def intersection(c: tuple[tuple[int, int], ...], s: Iterable[int], k: int) -> int:
    zero, one = 0, 0
    for i in s:
        z, o = c[i]
        zero |= z
        one |= o
    if zero & one:
        return 0
    return 1 << (k - (zero | one).bit_count())


def check(r: int, exhaustive: bool) -> None:
    k = 1 << (r - 1)
    f, g = paired(r)
    m = len(f)
    assert m == len(g) == r + (k * k - 1) // 3
    names = [sorted({abs(x) for c in h for x in c}) for h in (f, g)]
    assert names[0] == names[1] and len(names[0]) == k
    assert all(len(a) == len(b) for a, b in zip(f, g))
    assert max(map(len, f)) == (k - 1 if r >= 3 else k)
    for h in f, g:
        assert all(len({abs(x) for x in c}) == len(c) for c in h)
        assert r == 2 or len(set(map(frozenset, h))) == m
    a, b = encode(f), encode(g)
    n = len(a.encode("ascii"))
    assert len(b.encode("ascii")) == n
    assert list(map(len, a.splitlines())) == list(map(len, b.splitlines()))
    cf, cg = cubes(f), cubes(g)
    top = tuple(intersection(c, range(r), k) for c in (cf, cg))
    assert top == ((2, 1) if r % 2 == 0 else (1, 2))
    if exhaustive:
        assert truth(f) == [1 << (k - 1)]
        assert truth(g) == []
        probes = 0
        for d in range(r):
            for s in combinations(range(m), d):
                assert intersection(cf, s, k) == intersection(cg, s, k), (r, s)
                probes += 1
        assert probes == sum(comb(m, d) for d in range(r))
        evidence = f"profiles={probes} assignments_per_side={1<<k} models=1,0"
    else:
        # Validate the stronger statement that, after fixing the guards,
        # each level admits a single coordinate permutation preserving all
        # its clauses and all lower core clauses. No truth-table claim.
        off = r
        for h in range(r - 1, 0, -1):
            length = 1 << (2 * h - 2)
            count = 1 << h
            # The active mask includes all count high bits.
            active = ((1 << count) - 1) << (k - count)
            perm = tuple(j ^ (1 << (h - 1)) for j in range(k))
            def swap(mask: int) -> int:
                return sum(1 << perm[j] for j in range(k) if mask >> j & 1)
            for i in range(h):
                assert swap(cf[i][0] & active) == cg[i][0] & active
            if h >= 2:
                inactive = ((1 << k) - 1) ^ active
                for i in range(off, off + length):
                    for c in cf, cg:
                        assert c[i][0] & inactive == inactive
                        assert all(c[j][0] & c[i][1] for j in range(h, r))
                    assert swap(cf[i][0] & active) == cg[i][0] & active
                    assert swap(cf[i][1]) == cg[i][1]
            if h == 1:
                for c in cf, cg:
                    assert all(c[j][0] & c[off][1] for j in range(r))
                    assert intersection(c, (off,), k) == 2
                    for i in range(r, off):
                        assert intersection(c, (i, off), k) == int(i == off - 4)
            off += length
        assert off == m
        evidence = "level_maps=checked"
    print(f"r={r} k={k} m={m} bytes={n} core={top[0]},{top[1]} {evidence}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", nargs=2, metavar=("R", "sat|unsat"),
                        help="write one DIMACS instance to standard output")
    args = parser.parse_args()
    if args.emit:
        size, verdict = args.emit
        if verdict not in ("sat", "unsat"):
            parser.error("select sat or unsat")
        print(encode(paired(int(size))[verdict == "unsat"]), end="")
        return
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    for r in range(2, 10):
        check(r, r <= 5)


if __name__ == "__main__":
    main()
