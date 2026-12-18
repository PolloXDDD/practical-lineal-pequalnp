"""Independent sparse polynomial calculus checks over GF(3).

A monomial is a sorted tuple with repeats. The ambient quotient x^3=x
reduces positive odd powers to x and positive even powers to x^2.
The multiplication rule requires the premise to have degree < D.
"""
from collections import deque
from itertools import product

from .instance import groups


def bump(m, v):
    # The tuple is already in normal form in the ternary quotient.
    if m.count(v) == 2:
        k = m.index(v)
        return m[:k]+m[k+1:]
    return tuple(sorted(m+(v,)))


def axpy(p, q, a):
    r = p.copy()
    for m, b in q.items():
        c = (r.get(m, 0)+a*b) % 3
        if c:
            r[m] = c
        else:
            r.pop(m, None)
    return r


def mul(p, v):
    r = {}
    for m, a in p.items():
        j = bump(m, v)
        r[j] = (r.get(j, 0)+a) % 3
    return {j: a for j, a in r.items() if a}


def poly(c):
    p = {(): 1}
    for literal in c:
        q = mul(p, abs(literal))
        p = axpy(p, q, -1) if literal > 0 else q
    return p


def degree(p):
    return max(map(len, p), default=0)


def closure(f, D):
    """Span saturation by leading rows in a graded order, including Boolean rows."""
    basis, queue = {}, deque()

    def add(p):
        while p:
            j = max(p, key=lambda m: (len(m), m))
            if j not in basis:
                if p[j] == 2:
                    p = {m: 3-a for m, a in p.items()}
                basis[j] = p
                if len(j) < D:
                    queue.append(p)
                return
            p = axpy(p, basis[j], -p[j])

    if D >= 2:
        for v in range(1, f.variables+1):
            add({(v, v): 1, (v,): 2})
    for c in f.clauses:
        p = poly(c)
        if degree(p) <= D:
            add(p)
    steps = 0
    while queue and () not in basis:
        p = queue.popleft()
        for v in range(1, f.variables+1):
            steps += 1
            add(mul(p, v))
    return () in basis, len(basis), steps


def threshold(sizes):
    assert sizes and min(sizes) > 0
    return max(d+len(sizes)-i-1 for i, d in enumerate(sorted(sizes)))


def derive(f, sizes):
    """Construct and check a degree-optimal refutation with explicit local steps.

    Only inputs, variable products and linear combinations are used. Each
    intermediate polynomial is expanded and checked at the claimed degree.
    The input clause order is checked independently of the chosen proof order.
    """
    assert all(d > 0 for d in sizes)
    blocks = groups(sizes)
    assert f.variables == sum(sizes)
    assert f.clauses[:len(sizes)] == blocks
    table = {tuple(sorted(-v for v in c)): i
             for i, c in enumerate(f.clauses) if i >= len(blocks)}
    assert len(table) == len(f.clauses)-len(blocks)
    assert set(table) == set(product(*blocks))
    D = threshold(sizes)
    cost = dict(input=0, multiply=0, combine=0, max_degree=0, max_terms=0)

    def row(kind, p):
        deg = degree(p)
        assert deg <= D
        cost[kind] += 1
        cost['max_degree'] = max(cost['max_degree'], deg)
        cost['max_terms'] = max(cost['max_terms'], len(p))
        return p

    def times(p, v):
        assert degree(p) < D
        return row('multiply', mul(p, v))

    def combine(p, q, sign):
        return row('combine', axpy(p, q, sign))

    def ax(i):
        return row('input', poly(f.clauses[i]))

    # Eliminate smaller blocks first. Each new forbidden tuple is a monomial.
    active = {t: ax(i) for t, i in table.items()}
    order = sorted(range(len(blocks)), key=lambda i: len(blocks[i]))
    for step, i in enumerate(order):
        block = blocks[i]
        positive = ax(i)
        nxt = {}
        remaining = [blocks[j] for j in order[step+1:]]
        for t in product(*remaining):
            t = tuple(sorted(t))
            p = positive
            for v in t:
                p = times(p, v)
            # p contains the prefix times a product of (1-x) factors.
            for j in reversed(range(len(block))):
                q = active[tuple(sorted(t+(block[j],)))]
                for v in block[:j]:
                    q = combine(q, times(q, v), -1)
                p = combine(p, q, 1)
            assert p == {t: 1}
            nxt[t] = p
        active = nxt
    assert active == {(): {(): 1}} and cost['max_degree'] == D
    return cost
