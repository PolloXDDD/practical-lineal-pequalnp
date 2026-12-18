"""Deterministic generators. Only tests and benchmarks enumerate exclusions."""
from itertools import product


def groups(g):
    if g <= 0:
        raise ValueError("expected a positive number of groups")
    for j in range(g):
        yield list(range(4*j+1, 4*j+5))


def exclusion(digits):
    return [-(4*j+1+d) for j, d in enumerate(digits)]


def rows(g):
    for digits in product(range(4), repeat=g):
        yield exclusion(digits)


def instance(g, omit=None):
    yield from groups(g)
    for i, row in enumerate(rows(g)):
        if i != omit:
            yield row
