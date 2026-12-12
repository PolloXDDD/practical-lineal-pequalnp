"""Count proper colorings of every induced subgraph, then optimize search order."""
from math import factorial
from random import Random

from .examples import diamond_edges, diamonds, encode


def coloring_counts(b):
    """Each vertex has one absent state and three present colors."""
    n = 3 * b + 1
    before = [[] for _ in range(n)]
    for a, c in diamond_edges(b):
        before[max(a, c)].append(min(a, c))
    counts = [0] * (1 << n)
    colors = [-1] * n

    def visit(i, mask):
        if i == n:
            counts[mask] += 1
            return
        colors[i] = -1
        visit(i + 1, mask)
        occupied = {colors[j] for j in before[i]}
        for color in range(3):
            if color not in occupied:
                colors[i] = color
                visit(i + 1, mask | (1 << i))

    visit(0, 0)
    return counts


def extrema(counts):
    """Subset dynamic programming for all permutations, independently of SAT."""
    full = len(counts) - 1
    n = full.bit_length()
    result = []
    for choose in (min, max):
        score = [6] + [0] * full
        back = [None] * (full + 1)
        for mask in range(1, full + 1):
            previous, v = choose((score[mask ^ (1 << v)], v)
                                 for v in range(n) if mask >> v & 1)
            weight = 2 if mask.bit_count() == n - 1 else 5
            score[mask] = previous + weight * counts[mask]
            back[mask] = v
        order = []
        mask = full
        while mask:
            v = back[mask]
            order.append(v)
            mask ^= 1 << v
        result.append((score[full], order[::-1]))
    return result


def events(counts, order):
    mask = 0
    prefix = [1]
    for v in order[:-1]:
        mask |= 1 << v
        prefix.append(counts[mask])
    steps = sum(prefix[:-1])
    last = prefix[-1]
    return dict(nodes=5 * steps + 1 + 2 * last, branches=2 * steps + last,
                forced=steps, binary=last)


def samples(b):
    counts = coloring_counts(b)
    assert counts[-1] == 0
    n = 3 * b + 1
    for v in range(n):
        expected = (6 if v % 3 == 0 and 0 < v < n - 1 else 3) * 2**b
        assert counts[(1 << n) - 1 - (1 << v)] == expected
    (low, first), (high, last) = extrema(counts)
    print("diamond-orders", b, factorial(n), low, high)
    assert events(counts, first)["nodes"] == low
    assert events(counts, last)["nodes"] == high
    natural = list(range(n))
    assert events(counts, natural)["nodes"] == 66 * 2**b - 69
    rng = Random(0xD1A + b)
    for order in (natural, first, last, rng.sample(natural, n)):
        clauses = diamonds(b, order=order)
        yield encode(clauses), events(counts, order)
        # Interleave exclusions and positives, permute all root literals.
        start = 3 * n + 3 + 3 * len(diamond_edges(b))
        permuted = [rng.sample(row, 3) for row in clauses[start:]]
        # Preserve just the relative order of positive rows.
        positives = [row for row in permuted if min(row) > 0]
        bans = [row for row in permuted if max(row) < 0]
        rng.shuffle(bans)
        mixed = [positives.pop(0) if i % 3 == 0 and positives else bans.pop()
                 for i in range(len(permuted))]
        yield encode(clauses[:start] + mixed), events(counts, order)
