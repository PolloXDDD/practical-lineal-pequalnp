"""Canonical forbidden rows for paired parity checks."""


def relation(w, z, p, bit):
    for i in range(2):
        for j in range(2):
            yield [-w if i else w, -z if j else z, p if i ^ j ^ bit else -p]


def link(index, wrap, param, a, b):
    w = 2 * index + 1
    yield from relation(w, w + 1, param, a)
    yield from relation(w, 2 if wrap else w + 3, param, b)


def ring(edges):
    for i, (param, a, b) in enumerate(edges):
        yield from link(i, i + 1 == len(edges), param, a, b)


def grid(side, sat):
    n = side * side
    return ring([(2 * ((i + side) % n + 1), (i & 1), (i & 1) ^ (i == 0 and not sat))
                 for i in range(n)])
