"""Deterministic GF(2) rank in linear words. Intended for space accounting."""
from collections.abc import Sequence

Row = frozenset[int]


def _remainder(x: int, y: int) -> int:
    """Polynomial remainder over the binary field, represented by bit masks."""
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def _irreducible(poly: int, degree: int) -> bool:
    for divisor in range(2, 1 << (degree // 2 + 1)):
        if _remainder(poly, divisor) == 0:
            return False
    return True


class Field:
    def __init__(self, limit: int):
        degree = max(1, limit.bit_length())
        self.size = 1 << degree
        self.mod = next(p for p in range(self.size + 1, 2 * self.size, 2)
                        if _irreducible(p, degree))

    def mul(self, x: int, y: int) -> int:
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & self.size:
                x ^= self.mod
            y >>= 1
        return z


def rank(rows: Sequence[Row], columns: int) -> int:
    """Column indices are 0..columns-1. Rows of a sparse matrix over GF(2)."""
    r = len(rows)
    if not r or not columns:
        return 0
    bound = (r * (r + 1) + columns * (columns + 1)) // 2
    field = Field(bound)
    mul = field.mul

    def times(v: list[int], start: int) -> list[int]:
        # Product by D_row A D_col A^T with leading indices zeroed.
        temp = [0] * columns
        for i in range(start, r):
            if v[i]:
                for j in rows[i]:
                    temp[j] ^= v[i]
        for j in range(columns):
            temp[j] = mul(temp[j], powers[j + 1])
        out = [0] * r
        for i in range(start, r):
            value = 0
            for j in rows[i]:
                value ^= temp[j]
            out[i] = mul(value, powers[i + 1])
        return out

    best = 0
    # x=0 contributes rank 0. More than 'bound' points including 0 suffice.
    for x in range(1, bound + 1):
        powers = [1]
        for _ in range(max(r, columns)):
            powers.append(mul(powers[-1], x))
        coeff = [1]
        for i in reversed(range(r)):
            # Extend det(I+t B[i+1:,i+1:]) by the i-th row and column.
            first = [0] * r
            first[i] = 1
            v = times(first, i)
            h = [1, v[i]]
            for _ in range(r - i - 1):
                v[i] = 0
                v = times(v, i)
                h.append(v[i])
            new = [0] * len(h)
            for j, value in enumerate(coeff):
                if value:
                    for k in range(len(h) - j):
                        new[j + k] ^= mul(value, h[k])
            coeff = new
        best = max(best, max(i for i, value in enumerate(coeff) if value))
        if best == min(r, columns):
            break
    return best


def bounded_rank(rows: Sequence[Row], columns: int, *, capacity: int | None = None) -> int:
    """Try elimination first, switching to the polynomial algorithm on fill-in."""
    if capacity is None:
        capacity = columns + sum(map(len, rows))
    saved: dict[int, Row] = {}
    for row in rows:
        while row:
            pivot = max(row)
            if pivot not in saved:
                capacity -= len(row)
                if capacity < 0:
                    return rank(rows, columns)
                saved[pivot] = row
                break
            row ^= saved[pivot]
    return len(saved)
