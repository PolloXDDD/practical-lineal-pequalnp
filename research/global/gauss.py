"""Count models on occurring names by binary quadratic sums. See README.md."""

from __future__ import annotations

import argparse
import sys
from collections import defaultdict
from dataclasses import dataclass
from itertools import product

from reference.dimacs import Formula, parse

Clause = tuple[int, ...]
Gate = tuple[int, int, int]


@dataclass
class System:
    # A row (names, b) imposes XOR(names) = b on the underlying bits.
    rows: list[tuple[Clause, int]]
    gates: list[Gate]
    rest: list[Clause]


def extract(f: Formula) -> System:
    """Extract disjoint complete blocks, even with signs and reordering."""
    clauses = set()
    for raw in f.clauses:
        c = set(raw)
        if not any(-x in c for x in c):
            clauses.add(tuple(sorted(c, key=abs)))
    families = defaultdict(list)
    for c in sorted(clauses):
        if len(c) <= 3:
            families[(tuple(map(abs, c)), sum(x < 0 for x in c) % 2)].append(c)
    rows = []
    for (names, p), group in families.items():
        if not names or len(group) == 1 << (len(names) - 1):
            rows.append((names, p ^ 1))
            clauses.difference_update(group)

    gates = []
    for c in sorted(clauses):
        if len(c) != 3:
            continue
        for i, z in enumerate(c):
            a, b = (-t for j, t in enumerate(c) if j != i)
            left, right = tuple(sorted((a, -z), key=abs)), tuple(sorted((b, -z), key=abs))
            if left in clauses and right in clauses:
                gates.append((a, b, z))
                clauses.difference_update([left, right, c])
                break
    return System(rows, gates, sorted(clauses))


def bits(word: int):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def insert(pivots: dict[int, int], row: int) -> bool:
    """Bit zero is the affine constant. Return False on a contradiction."""
    while row > 1:
        i = row.bit_length() - 1
        if i not in pivots:
            pivots[i] = row
            return True
        row ^= pivots[i]
    return row == 0


def masks(system: System) -> list[int]:
    """Dependencies of the output rows modulo parity, input and residual rows."""
    pivots = {}

    def push(row: int, tag: int) -> int:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = (row, tag)
                return 0
            other, old = pivots[i]
            row ^= other
            tag ^= old
        return tag

    for names, _ in system.rows:
        push(sum(1 << x for x in names), 0)
    for a, b, _ in system.gates:
        push(1 << abs(a), 0)
        push(1 << abs(b), 0)
    for c in system.rest:
        for lit in c:
            push(1 << abs(lit), 0)
    basis = []
    for i, (_, _, z) in enumerate(system.gates):
        tag = push(1 << abs(z), 1 << i)
        if tag:
            basis.append(tag)
    return basis


def parametrization(k: int, pivots: dict[int, int]) -> list[int]:
    """Affine expressions for each name in the free variables."""
    forms = [0]
    free = 0
    for i in range(1, k + 1):
        if i not in pivots:
            free += 1
            expr = 1 << free
        else:
            row = pivots[i] ^ (1 << i)
            expr = row & 1
            for j in bits(row & ~1):
                expr ^= forms[j]
        forms.append(expr)
    return forms


class Quadratic:
    """Multilinear Boolean polynomial. Row i stores x_i*x_j only for 0 < j < i."""

    def __init__(self, d: int):
        self.rows = [0] * (d + 1)
        self.linear = 0  # includes the constant in bit zero

    def add_product(self, a: int, b: int) -> None:
        self.linear ^= a & b  # includes x_i^2 = x_i and the constant product
        if a & 1:
            self.linear ^= b & ~1
        if b & 1:
            self.linear ^= a & ~1
        for i in bits(a & ~1):
            self.rows[i] ^= b & ((1 << i) - 2)
        for i in bits(b & ~1):
            self.rows[i] ^= a & ((1 << i) - 2)

    def character_sum(self) -> int:
        """Consume q, returning sum_t (-1)^q(t)."""
        rows = self.rows
        d = len(rows) - 1
        exponent = d
        for i in range(d, 0, -1):
            if not rows[i]:
                if self.linear >> i & 1:
                    return 0
                continue
            # q = x_i*x_j + x_i*a + x_j*b + rest; summing out i,j
            # contributes 2*(-1)^(a*b + rest). The emptied j is skipped.
            j = rows[i].bit_length() - 1
            a = (rows[i] ^ (1 << j)) | ((self.linear >> i) & 1)
            b = rows[j] | ((self.linear >> j) & 1)
            for h in range(j + 1, i):
                if rows[h] >> j & 1:
                    b |= 1 << h
                    rows[h] ^= 1 << j
            rows[i] = rows[j] = 0
            self.linear &= ~((1 << i) | (1 << j))
            self.add_product(a, b)
            exponent -= 1
        return (-1 if self.linear & 1 else 1) << exponent


def sum_masks(k: int, pivots: dict[int, int], gates: list[Gate], basis: list[int]) -> int:
    """The zero mask contributes exactly the size of the affine space."""
    d = k - len(pivots)
    total = 1 << d
    if not basis:
        return total
    forms = parametrization(k, pivots)

    def signed(lit: int) -> int:
        return forms[abs(lit)] ^ int(lit < 0)

    for selection in range(1, 1 << len(basis)):
        mask = 0
        for i in bits(selection):
            mask ^= basis[i]
        q = Quadratic(d)
        for j in bits(mask):
            a, b, z = gates[j]
            q.linear ^= signed(z)
            q.add_product(signed(a), signed(b))
        total += q.character_sum()
    return total


def enumerate_free(k: int, pivots: dict[int, int], system: System) -> int:
    forms = parametrization(k, pivots)
    count = 0
    for seed in range(1 << (k - len(pivots))):
        t = (seed << 1) | 1

        def value(lit: int) -> int:
            return ((forms[abs(lit)] & t).bit_count() & 1) ^ (lit < 0)

        if all(value(z) == value(a) & value(b) for a, b, z in system.gates) and all(
            any(value(lit) for lit in c) for c in system.rest
        ):
            count += 1
    return count


@dataclass(frozen=True)
class Result:
    rows: int
    gates: int
    residual: int
    free: int
    mask_dimension: int
    method: str
    models: int

    def report(self) -> str:
        answer = "SAT" if self.models else "UNSAT"
        return (f"{answer} {self.rows} {self.gates} {self.residual} {self.free} "
                f"{self.mask_dimension} {self.method} {self.models:#x}")


def residual_groups(clauses: list[Clause]) -> list[list[Clause]]:
    groups = defaultdict(list)
    for c in clauses:
        groups[tuple(map(abs, c))].append(c)
    return list(groups.values())


def count(f: Formula) -> Result:
    k = f.variables
    system = extract(f)
    p, g, c = len(system.rows), len(system.gates), len(system.rest)
    pivots = {}
    for names, rhs in system.rows:
        if not insert(pivots, sum(1 << x for x in names) | rhs):
            return Result(p, g, c, 0, 0, "conflict", 0)
    d = k - len(pivots)
    basis = masks(system)
    h = len(basis)
    groups = residual_groups(system.rest)
    if d < h + sum(len(group).bit_length() for group in groups):
        return Result(p, g, c, d, h, "direct", enumerate_free(k, pivots, system))

    total = 0
    # Distinct clauses with the same names cannot simultaneously be false.
    # Select no falsification or one falsification in each group.
    for selection in product(*([()] + group for group in groups)):
        rows = pivots.copy()
        if all(insert(rows, (1 << abs(lit)) | (lit < 0))
               for clause in selection for lit in clause):
            term = sum_masks(k, rows, system.gates, basis)
            total += -term if sum(map(bool, selection)) & 1 else term
    assert total >= 0 and total % (1 << g) == 0
    return Result(p, g, c, d, h, "gauss", total >> g)


def solve(f: Formula) -> bool:
    return bool(count(f).models)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    try:
        result = count(parse(sys.stdin.buffer.read()))
    except ValueError as exc:
        parser.error(str(exc))
    print(result.report() if args.stats else ("SAT" if result.models else "UNSAT"))


if __name__ == "__main__":
    main()
