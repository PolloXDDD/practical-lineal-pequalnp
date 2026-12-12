"""Adversarial tests for adaptive queries of labeled cube intersections."""
from itertools import combinations
from math import comb
from trade import cubes, encode, intersection, truth


def make(d: int, switch: tuple[int, ...] = ()):
    """The two selectors have the largest names and occupy matching slots."""
    assert d >= 3
    first = 10 ** (len(str(d + 1)) - 1)
    ids = range(first, first + d + 1)
    pairs = []
    for a in range(1 << (d - 1)):
        row = tuple(-ids[i] if a >> i & 1 else ids[i] for i in range(d - 1))
        for b in (0, 1):
            selector = ids[d - 1 + ((a & 1) ^ int(a in switch and b == 0))]
            clause = row + ((-selector if b else selector),)
            pairs.append(tuple(sorted(clause, key=lambda x: (x < 0, abs(x)))))
    return tuple(pairs)


def required(d: int) -> int:
    classes = [comb(d, t) for t in range(d + 1)]
    return sum(i * j - max(i, j) for i, j in zip(classes, classes[1:]))


def metadata(f):
    signs = tuple(tuple(x > 0 for x in c) for c in f)
    # Counts by sign class and position, independent of label permutations
    # within each class.
    hist = sorted((sum(x < 0 for x in c), i, y) for c in f for i, y in enumerate(c))
    return signs, hist


def check(d: int) -> None:
    m = 1 << d
    f = make(d)
    cf = cubes(f)
    assert len(f) == m == len(set(f))
    assert not truth(f)
    assert all(intersection(cf, [i], d + 1) == 2 for i in range(m))
    assert all(intersection(cf, p, d + 1) == 0 for p in combinations(range(m), 2))
    meta = metadata(f)
    n = len(encode(f).encode("ascii"))
    count = 0
    for a, b in combinations(range(1 << (d - 1)), 2):
        if a.bit_count() != b.bit_count() or not ((a ^ b) & 1):
            continue
        g = make(d, (a, b))
        assert meta == metadata(g)
        assert len(g) == len(set(g)) == m
        assert len(encode(g).encode("ascii")) == n
        assert len(truth(g)) == 2
        cg = cubes(g)
        assert all(intersection(cg, [i], d + 1) == 2 for i in range(m))
        wanted = {(2*a, 2*a + 1), (2*b, 2*b + 1)}
        for p in combinations(range(m), 2):
            assert intersection(cg, p, d + 1) == int(p in wanted)
        # There are no triple intersections since the only nonempty pairs
        # form a matching.
        count += 1
    assert count == comb(2*d - 4, d - 3)
    print(f"d={d} prefixes_swapped_in_pairs={count} baseline_models=0 switched_models=2")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    for d in range(3, 8):
        check(d)
    print("d clauses bytes lower_bound_on_pair_queries 2n+10")
    for d in range(3, 16):
        f = make(d)
        m = 1 << d
        n = len(encode(f).encode("ascii"))
        assert comb(2*d, d - 1) - 2*m <= required(d) <= comb(2*d, d - 1)
        print(d, m, n, required(d), 2*n + 10)


if __name__ == "__main__":
    main()
