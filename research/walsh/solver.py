"""Exact loss projection on the span of the reachable parity patterns."""
from dataclasses import dataclass
import sys
from ..word.solver import normalize, continuation
from ..word.format import decode

WIDTH = 3
RANK = 4
LIMIT = 1 << RANK


@dataclass
class Report:
    modulus: int = 128
    pivots: int = 0
    peak_rank: int = 0
    generated: int = 0
    contexts: int = 0
    reason: str = "projected"
    minimum: int = -1

    def line(self):
        return (f"{self.reason} {self.minimum} {self.modulus} {self.pivots} "
                f"{self.peak_rank} {self.generated} {self.contexts}")


def symmetric(a, b):
    """Symmetric difference of two sorted tuples, without a hash table."""
    return tuple(sorted([x for x in a if x not in b] + [x for x in b if x not in a]))


def lift(residue, positive, negative, modulus):
    # All coefficients use scale eight, so B is four times a loss difference.
    value = ((residue + 4 * negative) % modulus) - 4 * negative
    if value > 4 * positive or value % 4:
        raise ArithmeticError("signed sensitivity bound")
    return value


def transform(table):
    """Unnormalized Walsh transform in-place. Integer addition and subtraction."""
    half = 1
    while half < len(table):
        for base in range(0, len(table), half * 2):
            for i in range(base, base + half):
                a, b = table[i], table[i + half]
                table[i], table[i + half] = a + b, a - b
        half *= 2


def compile_clauses(data, report):
    tape, k = normalize(data)
    pos, neg = [0] * (k+1), [0] * (k+1)
    clauses, c, taut = [], [], False
    for x in tape:
        if x:
            if taut or x in c:
                continue
            if x ^ 1 in c:
                taut = True
            elif len(c) == WIDTH:
                report.reason = "input-width"
                return None
            else:
                c.append(x)
        else:
            if not taut:
                clauses.append(c)
                for y in c:
                    (neg if y & 1 else pos)[y >> 1] += 1
            c, taut = [], False
    # Stable degree order via buckets. The pivot order uses original degrees.
    groups = [[] for _ in range(len(clauses)+1)]
    for v in range(1, k+1):
        groups[pos[v]+neg[v]].append(v)
        while 4 * (pos[v]+neg[v]) >= report.modulus:
            report.modulus *= 2
    order = [v for group in groups for v in group]
    index = [0] * (k+1)
    for j, v in enumerate(order):
        index[v] = j
    return clauses, pos, neg, order, index


def project(data: bytes, audit=None) -> Report:
    """On success compute min #false clauses exactly. On a cap return a reason."""
    r = Report()
    parsed = compile_clauses(data, r)
    if parsed is None:
        return r
    clauses, positive, negative, order, index = parsed
    buckets = [[] for _ in order]
    constant = 0

    def add(mask, coeff):
        nonlocal constant
        if coeff == 0:
            return
        if not mask:
            constant += coeff
        else:
            buckets[mask[0]].append((mask[1:], coeff % r.modulus))
        r.generated += 1

    for c in clauses:
        for subset in range(1 << len(c)):
            mask = []
            u = 8 >> len(c)
            for j, x in enumerate(c):
                if (subset >> j) & 1:
                    mask.append(index[x >> 1])
                    if x & 1:
                        u = -u
            add(tuple(sorted(mask)), u)

    for i, v in enumerate(order):
        if audit is not None:
            audit(i, order, constant, buckets, r.modulus)
        # Only this bucket is merged, retaining first occurrence order.
        tails, coeff = [], []
        for tail, value in buckets[i]:
            if tail not in tails:
                if len(tails) == LIMIT:
                    r.reason = "distinct"
                    return r
                tails.append(tail)
                coeff.append(0)
            j = tails.index(tail)
            coeff[j] = (coeff[j] + value) % r.modulus
            if not coeff[j]:
                tails.pop(j)
                coeff.pop(j)
        buckets[i] = []
        star = [(tail, w) for tail, w in zip(tails, coeff) if w]
        if not star:
            r.pivots += 1
            continue
        # Factor out the first character. Only differences can affect |B|.
        base = star[0][0]
        span, values = [()], [0]
        rank = 0
        for tail, w in star:
            delta = symmetric(tail, base)
            if delta not in span:
                if rank == RANK:
                    r.reason = "rank"
                    return r
                span.extend([symmetric(t, delta) for t in span])
                values.extend([0] * len(values))
                rank += 1
            values[span.index(delta)] = w
        # An independent base character can be fixed to +1 in every
        # context. Otherwise its actual sign is needed for asymmetric lifting.
        phase = span.index(base) if base in span else 0
        r.peak_rank = max(r.peak_rank, rank)
        r.contexts += len(values)
        transform(values)
        for j, value in enumerate(values):
            if (j & phase).bit_count() & 1:
                value = -value
            values[j] = abs(lift(value, positive[v], negative[v], r.modulus))
        transform(values)
        for mask, numerator in zip(span, values):
            if not numerator:
                continue
            if len(mask) > WIDTH:
                r.reason = "output-width"
                return r
            if numerator % len(values):
                r.reason = "precision"
                return r
            add(mask, -(numerator // len(values)))
        r.pivots += 1
    if audit is not None:
        audit(len(order), order, constant, buckets, r.modulus)
    if not (0 <= constant <= 8 * len(clauses)) or constant % 8:
        raise ArithmeticError("inexact final loss")
    r.minimum = constant // 8
    return r


def solve(data: bytes):
    r = project(data)
    return (r.minimum == 0 if r.minimum >= 0 else continuation(data)), r


if __name__ == "__main__":
    raw = sys.stdin.buffer.read()
    try:
        decode(raw)
    except ValueError as e:
        print(e, file=sys.stderr)
        raise SystemExit(2)
    ans, info = solve(raw)
    print("SAT" if ans else "UNSAT")
    print(info.line(), file=sys.stderr)
