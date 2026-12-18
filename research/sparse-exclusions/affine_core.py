"""Exact affine recognition for full negative tables on Boolean blocks.

Not a general SAT solver or a bound for global elimination. A non-affine
relation returns None. A locally empty relation returns the equation 0 = 1.
"""
from collections import Counter
from itertools import product
from random import Random

from affine_components import project_low_degree
from affine_cycle import recover, seed


def mask(row):
    return sum(v << i for i, v in enumerate(row))


def affine_rows(arity, rows):
    """Return local (mask, rhs) equations, or None for a non-affine relation."""
    if not rows:
        return []
    bad = {mask(r) for r in rows}
    # A nonempty proper affine set allows at most half the Boolean cube.
    # Reject sparse non-affine tables before building a domain mask or list.
    if len(bad).bit_length() < arity:
        return None
    domain = 1 << arity
    if len(bad) == domain:
        return [(0, 1)]
    good = [v for v in range(domain) if v not in bad]
    anchor = good[0]
    basis = {}

    def reduce(v, current):
        for p, row in current:
            if v >> p & 1:
                v ^= row
        return v

    ordered = []
    for x in good:
        row = reduce(x ^ anchor, ordered)
        if row:
            basis[row.bit_length() - 1] = row
            ordered = sorted(basis.items(), reverse=True)
    if len(good) != 1 << len(basis):
        return None  # The affine span contains more points than the table.

    # Reduction is linear. x is in the affine span iff reduce(x) equals
    # reduce(anchor). Evaluate that linear map on the coordinate basis.
    columns = [reduce(1 << i, ordered) for i in range(arity)]
    target = reduce(anchor, ordered)
    return [(sum(((v >> p) & 1) << i for i, v in enumerate(columns)),
             (target >> p) & 1)
            for p in range(arity) if p not in basis]


def factor_equations(factors):
    for scope, rows in factors:
        equations = affine_rows(len(scope), rows)
        if equations is None:
            yield None
            return
        for bits, rhs in equations:
            yield {x for i, x in enumerate(scope) if (bits >> i) & 1}, rhs


def solve_affine(factors, meter=None, *, project=False):
    """Decide an all-affine normalized component using sparse GF(2) rows."""
    if meter is None:
        meter = Counter()
    equations = factor_equations(factors)
    partial = False
    if project:
        batch = list(equations)
        if batch and batch[-1] is None:
            batch.pop()
            partial = True
        cyclic = recover(batch, meter)
        if cyclic is not None:
            solution = seed(cyclic[1], meter)
            return False if solution is None else (None if partial else True)
        equations = project_low_degree(batch, meter)
    pivots = {}
    for equation in equations:
        if equation is None:
            return None
        row, rhs = equation
        meter["equations"] += 1
        while row:
            meter["max_width"] = max(meter["max_width"], len(row))
            p = max(row)
            if p not in pivots:
                pivots[p] = row, rhs
                break
            older, other_rhs = pivots[p]
            meter["xors"] += 1
            meter["support_touches"] += len(row) + len(older)
            row ^= older
            rhs ^= other_rhs
        else:
            if rhs:
                return False
    return None if partial else True


def check():
    from check import brute
    from dimacs_core import decide, parity_ring, print_dimacs

    vectors = list(product(range(2), repeat=3))
    affine_count = 0
    for flag in range(256):
        bad = {row for i, row in enumerate(vectors) if flag >> i & 1}
        good = {i for i, row in enumerate(vectors) if row not in bad}
        # Independent closed-under-a xor b xor c test.
        closed = all((a ^ b ^ c) in good for a, b, c in product(good, repeat=3))
        eqs = affine_rows(3, bad)
        assert (eqs is not None) == closed
        if eqs is not None:
            rebuilt = {i for i, row in enumerate(vectors)
                       if all((mask(row) & lhs).bit_count() % 2 == rhs for lhs, rhs in eqs)}
            assert rebuilt == good
            affine_count += 1
    # Early rejection of a tiny forbidden table with a huge implicit domain.
    assert affine_rows(10000, [tuple([0]*10000)]) is None
    assert affine_rows(10000, []) == []

    rng = Random(20261218)
    for i in range(2048):
        n = 6
        bits = [rng.randrange(2) for _ in range(n)]
        raw = []
        for _ in range(rng.randrange(15)):
            scope = tuple(rng.sample(range(n), rng.randrange(1, 5)))
            lhs = [rng.randrange(2) for _ in scope]
            rhs = sum(bits[v] * a for v, a in zip(scope, lhs)) % 2 if i % 2 else rng.randrange(2)
            bad = [a for a in product((0, 1), repeat=len(scope))
                   if sum(v*c for v, c in zip(a, lhs)) % 2 != rhs]
            raw.append((scope, bad + bad[:1]))
        truth = brute([1]*n, raw)
        assert solve_affine(raw) == solve_affine(raw, project=True) == truth
    print(f"256 ternary relations checked, {affine_count} affine incl. empty; 2048 networks vs brute force")
    for n in (6, 12, 96, 1536):
        for flip in (False, True):
            factors = parity_ring(n, flip)
            meter = Counter()
            assert solve_affine(factors, meter) == (not flip)
            clauses = [list(zip(scope, row)) for scope, rows in factors for row in rows]
            rng.shuffle(clauses)
            assert decide(print_dimacs([str(i+1).encode() for i in range(n)], clauses)) == (not flip)
            print(f"parity {n}, flip {flip}: {dict(meter)}")


if __name__ == "__main__":
    check()
