"""Rings and independent certificates with reusable parameters."""
from collections import Counter
import random

from research.word.format import encode

# Each row is (index of a linear bit, two positive indices of product bits,
# bias). Linear indices are zero-based, product indices one-based.
Gate = tuple[int, int, int, int]


def cnf(gates: list[Gate]):
    g = len(gates)
    for i, (j, p, q, c) in enumerate(gates):
        x = 4 * i + 1
        z = 4 * ((i+1) % g) + 1
        t = 4 * j + 3
        for r in (0, 1):
            for u in (0, 1):
                a = x if c ^ r ^ u else -x
                b = -z if r else z
                d = -t if u else t
                yield [a, b, d, 2*p]
                yield [a, b, d, 2*q]
                yield [-a, b, d, -2*p, -2*q]


def linear_oracle(gates: list[Gate]):
    bias = sum(c for _, _, _, c in gates) % 2
    singles = Counter(j for j, _, _, _ in gates)
    pairs = Counter((p, q) for _, p, q, _ in gates)
    return not bias or any(v % 2 for v in singles.values()) or any(v % 2 for v in pairs.values())


def paired(g, sat=False, seed=1):
    """A scrambled list. At SAT, exactly two pairs of product indices have odd count."""
    if g < 2 or g & 1:
        raise ValueError("paired requires a positive even gate count")
    rng = random.Random(seed)
    pairs = []
    labels = []
    for i in range(g // 2):
        p = i + 1
        q = (1 << 30) - 1 - i
        pairs.extend([(p, q), (p, q)])
        labels.extend([i, i])
    if sat:
        pairs[-1] = (g, (1 << 30) - 1)
    rng.shuffle(pairs)
    rng.shuffle(labels)
    return [(j, p, q, int(i == 0)) for i, (j, (p, q)) in enumerate(zip(labels, pairs))]


def binary(g, sat=False, seed=1):
    return encode(cnf(paired(g, sat, seed)))
