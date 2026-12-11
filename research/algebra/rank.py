"""Reproducible finite checks for the clause-prefix lower bounds in rank.md."""

from itertools import product
from math import comb


def pins(x, offset=0):
    # Pin each pair to (bit, 1-bit). The two identifiers have equal length.
    return [
        (literal,)
        for i, bit in enumerate(x, 1)
        for a in [offset + 2 * i]
        for literal in ((a, -a - 1) if bit else (-a, a + 1))
    ]


def equality(x, y, baseline=False):
    a = pins(x)
    if baseline:
        a[1] = (-a[0][0],)
    return 2 * len(x) + 1, a, pins(y)


def difference(x, y, baseline=False):
    k = len(x)
    a = [tuple(range(2, 2 * k + 2))]
    a += [(-(2 * i + 1 - bit),) for i, bit in enumerate(x, 1)]
    if baseline:
        a[2] = a[1]
    return 2 * k + 1, a, [(-(2 * i + bit),) for i, bit in enumerate(y, 1)]


def hadamard(x, y):
    # Product and running parity bits occupy distinct positions after the pins.
    k = len(x)
    zero = 4 * k + 2
    a = pins(x) + [(-zero,)]
    for i in range(1, k + 1):
        u, v = 2 * i, 2 * (k + i)
        s, p, t = zero + 2 * i - 2, zero + 2 * i - 1, zero + 2 * i
        a += [(-p, u), (-p, v), (p, -u, -v)]
        a += [(s, p, -t), (s, -p, t), (-s, p, t), (-s, -p, -t)]
    a.append((-zero - 2 * k,))
    return zero + 2 * k, a, pins(y, 2 * k)


def ascii_parts(instance):
    nvars, a, b = instance
    def encode(clauses):
        return "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    return f"p cnf {nvars} {len(a) + len(b)}\n" + encode(a), encode(b)


def satisfiable(instance):
    """Exhaust all assignments to the variables left after applying units."""
    _, a, b = instance
    forced = {}
    for clause in a + b:
        if len(clause) == 1:
            x = clause[0]
            if forced.setdefault(abs(x), x > 0) != (x > 0):
                return False
    free = sorted({abs(x) for c in a + b for x in c} - forced.keys())
    for bits in product((False, True), repeat=len(free)):
        values = forced | dict(zip(free, bits))
        if all(any(values[abs(x)] == (x > 0) for x in c) for c in a + b):
            return True
    return False


def check(k, build, target, baseline=None):
    words = list(product((0, 1), repeat=k))
    lengths, matrix = set(), []
    for x in words:
        row = []
        for y in words:
            instance = build(x, y)
            lengths.add(tuple(map(len, ascii_parts(instance))))
            decision = satisfiable(instance)
            assert decision == target(x, y), (k, x, y)
            row.append(1 if decision else -1)
        matrix.append(row)
    if baseline is not None:
        for y in words:
            instance = build(words[0], y, True)
            lengths.add(tuple(map(len, ascii_parts(instance))))
            assert satisfiable(instance) == baseline
    else:
        for i, a in enumerate(matrix):
            for j, b in enumerate(matrix):
                assert sum(s * t for s, t in zip(a, b)) == (len(words) if i == j else 0)
    assert len(lengths) == 1
    na, nb = lengths.pop()
    count = len(words) ** 2 + (baseline is not None) * len(words)
    print(f"{build.__name__} bits={k} prefix={na} suffix={nb} bytes={na+nb} instances={count}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python without -O.")
    for k in range(2, 7):
        check(k, equality, lambda x, y: x == y, False)
        check(k, difference, lambda x, y: x != y, True)
    for k in range(1, 5):
        check(k, hadamard, lambda x, y: sum(u * v for u, v in zip(x, y)) % 2 == 0)
    for r in (1, 2, 3, 4, 8, 16):
        k = 64
        lo, hi = 0, 1 << k
        while lo + 1 < hi:
            d = (lo + hi) // 2
            if comb(d + r, r) - 1 >= 1 << k:
                hi = d
            else:
                lo = d
        print(f"bits={k} degree={r} min_dimension_from_zero_test_bound={hi}")
    print("PASS")
