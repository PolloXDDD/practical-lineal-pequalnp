"""Independent exhaustive checks for rank and affine covers. No SAT oracle here."""
from itertools import combinations, product
from random import Random

from .solver import Dense, Sparse, Stats, cover, packing, tight_cover
from .sparse_rank import rank, bounded_rank


def expand(vectors):
    """Enumerate the entire binary span, including zero."""
    span = {0}
    for v in vectors:
        span.update([x ^ v for x in span])
    return frozenset(span)


def entries(mask: int) -> frozenset[int]:
    return frozenset(i for i in range(mask.bit_length()) if (mask >> i) & 1)


def check_rank() -> None:
    checked = fallback = 0

    def test(rows, n):
        nonlocal checked, fallback
        want = len(expand(rows)).bit_length() - 1
        matrix = list(map(entries, rows))
        assert rank(matrix, n) == bounded_rank(matrix, n) == want, (matrix, n)
        if any(rows):
            assert bounded_rank(matrix, n, capacity=0) == want
            fallback += 1
        checked += 1

    for m, n in product(range(4), repeat=2):
        for rows in product(range(1 << n), repeat=m):
            test(rows, n)
    rng = Random(1701)
    for m in range(4, 9):
        for n in (m - 2, m, m + 2):
            for _ in range(5):
                rows = [rng.randrange(1 << n) for _ in range(m - 1)]
                test([*rows, rows[0] ^ rows[1]], n)
                test([*rows, rng.randrange(1 << n)], n)
    print("rank matrices", checked, "including forced restarts", fallback)


def planes(d):
    """All unordered triples of nonzero points of a binary two-space."""
    return [(a, b, a ^ b) for a in range(1, 1 << d) for b in range(a + 1, 1 << d)
            if a ^ b > b]


def all_spaces(d):
    spaces = {frozenset({0})}
    for v in range(1, 1 << d):
        spaces.update([s | frozenset(x ^ v for x in s) for s in spaces if v not in s])
    return sorted(spaces, key=len)


def instances(d):
    options = planes(d)
    if d < 5:
        for m in range((len(options) if d < 4 else 3) + 1):
            yield from combinations(options, m)
    else:
        rng = Random(314159)
        for _ in range(250):
            yield rng.sample(options, rng.randrange(2, 15))


def check_covers(d: int) -> None:
    spaces = all_spaces(d)
    total = tight = loose = maximum = streamed = 0
    for family in instances(d):
        total += 1
        # Lift to an extra affine equation y = 1 + x1. Include y and offsets
        # in the input to exercise quotienting, invisible to the span oracle.
        equation = (1 << (d + 1)) ^ 3

        def lift(x: int) -> int:
            return (x << 1) ^ (equation if x & 1 else 0) ^ ((x >> 1) & 1)

        def drop(x: int) -> int:
            return (x ^ (equation if x >> (d + 1) else 0)) >> 1

        def hits(s) -> bool:
            return all(not s.isdisjoint(p) for p in family)

        optimum = len(next(s for s in spaces if hits(s))).bit_length() - 1
        gates = [(lift(u), lift(v), 0) for u, v, _ in family]
        dense = Dense()
        dense.add(equation)
        pack = packing(dense, gates)
        r = len(pack)
        assert r <= optimum <= 2 * r
        if optimum == r:
            tight += 1
        else:
            loose += 1
        maximum = max(maximum, optimum - r)
        choice = tight_cover(dense, gates, pack)
        assert (choice is not None) == (optimum == r), family
        for approx in (False, True):
            answer = cover(dense, gates, Stats(), approx)
            selected = expand(map(drop, answer))
            assert len(answer) == (2 * r if approx else optimum)
            assert len(selected) == 1 << len(answer) and hits(selected), (family, answer)
            if choice is not None and not approx:
                assert choice == answer
            if d <= 3 or total % (300 if d == 4 else 35) == 0:
                sparse = Sparse(d + 1)
                sparse.add(entries(equation))
                rows = [tuple(map(entries, gate)) for gate in gates]
                assert cover(sparse, rows, Stats(), approx) == list(map(entries, answer))
                streamed += int(not approx)
    print("dimension", d, "subspaces", len(spaces), "families", total,
          "tight", tight, "loose", loose, "maximum gap", maximum, "also streamed", streamed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    check_rank()
    for dimension in range(2, 6):
        check_covers(dimension)
