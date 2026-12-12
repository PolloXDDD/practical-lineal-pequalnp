"""Joint Boolean quadratic SAT solver. Worst-case exponential. See joint.md."""
from dataclasses import dataclass
from itertools import product
from typing import TypeAlias

from reference.dimacs import Formula, parse
from .cnf import and_block, xor_block
from .recognize import decide_flow
from .sparse_rank import bounded_rank
from .labels import choose

Form: TypeAlias = int | frozenset[int]
Gate: TypeAlias = tuple[Form, Form, Form]  # a*b = c
Plane: TypeAlias = tuple[Form, Form]


class Dense:
    """Fast reference implementation with bit-packed, potentially dense rows."""
    one = 1
    zero = 0

    def __init__(self, _nvars: int = 0):
        self.rows: dict[int, int] = {}

    def copy(self):
        out = Dense()
        out.rows = self.rows.copy()
        return out

    @staticmethod
    def var(i: int) -> int:
        return 1 << i

    def contains(self, row: int) -> bool:
        while row:
            other = self.rows.get(row.bit_length() - 1)
            if other is None:
                return False
            row ^= other
        return True

    def add(self, row: int) -> bool:
        while row:
            index = row.bit_length() - 1
            other = self.rows.get(index)
            if other is None:
                self.rows[index] = row
                return True
            row ^= other
        return False

    def pop(self) -> None:
        self.rows.popitem()

    def direction(self, f: int) -> int:
        """Reduce every pivot, then remove the affine offset."""
        out = 0
        while f:
            i = f.bit_length() - 1
            if i in self.rows:
                f ^= self.rows[i]
            else:
                out |= 1 << i
                f ^= 1 << i
        return out & -2


class Sparse:
    """Bounded-support equations retained verbatim. Expensive exact rank tests."""
    one = frozenset((0,))
    zero = frozenset()

    def __init__(self, nvars: int = 0):
        self.cols = nvars + 1
        self.rows: list[frozenset[int]] = []

    def copy(self):
        out = Sparse(self.cols - 1)
        out.rows = self.rows.copy()
        return out

    @staticmethod
    def var(i: int) -> frozenset[int]:
        return frozenset((i,))

    def contains(self, row: frozenset[int]) -> bool:
        if not row or row in self.rows:
            return True
        if any(all(j not in r for r in self.rows) for j in row):
            return False
        return bounded_rank([*self.rows, row], self.cols) == len(self.rows)

    def add(self, row: frozenset[int]) -> bool:
        if self.contains(row):
            return False
        self.rows.append(row)
        return True

    def pop(self) -> None:
        self.rows.pop()


Space: TypeAlias = Dense | Sparse


@dataclass
class Stats:
    flow: bool = False
    products: int = 0
    single: int = 0
    pair: int = 0
    packing: int = 0
    cover_nodes: int = 0
    tight_checks: int = 0
    dimension: int = 0
    cells: int = 0


def compile_system(f: Formula, sparse: bool) -> tuple[Space, list[Gate]]:
    """Recognize ordered gate blocks. Convert every other clause directly."""
    k = f.variables
    clauses = f.clauses
    upper = k + sum(max(0, len(c) - 2) for c in clauses)
    space = (Sparse if sparse else Dense)(upper)
    gates = []

    def lit(x: int) -> Form:
        return space.var(abs(x)) ^ (space.one if x < 0 else space.zero)

    i = 0
    while i < len(clauses):
        clause = clauses[i]
        if len(clause) == 3:
            a, b, z = clause
            if clauses[i:i + 4] == xor_block(a, b, -z):
                space.add(lit(a) ^ lit(b) ^ lit(-z))
                i += 4
                continue
        if len(clause) == 2 and i + 1 < len(clauses) and len(clauses[i + 1]) == 2:
            z, a = clause
            b = clauses[i + 1][1]
            if clauses[i:i + 3] == and_block(a, b, -z):
                gates.append((lit(a), lit(b), lit(-z)))
                i += 3
                continue
        i += 1
        if not clause:
            space.add(space.one)
        elif len(clause) == 1:
            space.add(lit(-clause[0]))
        else:
            tail = lit(-clause[0])
            for x in clause[1:-1]:
                k += 1
                gates.append((tail, lit(-x), space.var(k)))
                tail = space.var(k)
            gates.append((tail, lit(-clause[-1]), space.zero))
    return space, gates


def truth(space: Space, f: Form) -> int | None:
    if space.contains(f):
        return 0
    if space.contains(f ^ space.one):
        return 1
    return None


def affine(space: Space, u: Form, v: Form) -> Form | None:
    """Affine equivalent of u*v when the two directions are dependent."""
    a = truth(space, u)
    if a is not None:
        return v if a else space.zero
    b = truth(space, v)
    if b is not None:
        return u if b else space.zero
    c = truth(space, u ^ v)
    if c is not None:
        return space.zero if c else u
    return None


def coordinates(space: Space, x: Form, u: Form, v: Form):
    for a, b, t in ((1, 0, u), (0, 1, v), (1, 1, u ^ v)):
        c = truth(space, x ^ t)
        if c is not None:
            return a, b, c
    return None


def cancel(space: Space, first: Gate, second: Gate) -> Form | None:
    """Difference of two products on the same plane, including offsets."""
    u, v, z = first
    s, t, w = second
    left = coordinates(space, s, u, v)
    if left is None:
        return None
    right = coordinates(space, t, u, v)
    if right is None:
        return None
    a, b, c = left
    d, e, f = right
    assert (a & e) ^ (b & d)
    out = z ^ w
    if (a & d) ^ (a & f) ^ (c & d):
        out ^= u
    if (b & e) ^ (b & f) ^ (c & e):
        out ^= v
    if c & f:
        out ^= space.one
    return out


def consequence(space: Space, gates: list[Gate]) -> tuple[Form, int] | None:
    """Return one new row and the number of gates used to obtain it."""
    seen = {}
    reps = []
    for gate in gates:
        u, v, z = gate
        a = affine(space, u, v)
        if a is not None:
            if not space.contains(z ^ a):
                return z ^ a, 1
            continue
        if isinstance(space, Dense):
            x, y = space.direction(u), space.direction(v)
            key = tuple(sorted((x, y, x ^ y)))
            if key not in seen:
                seen[key] = gate
                continue
            row = cancel(space, seen[key], gate)
            assert row is not None
        else:
            row = None
            for other in reps:
                row = cancel(space, other, gate)
                if row is not None:
                    break
            if row is None:
                reps.append(gate)
                continue
        if not space.contains(row):
            return row, 2
    return None


def saturate(space: Space, gates: list[Gate], stats: Stats) -> bool:
    """Return False if contradiction follows, True if the fixed point is consistent."""
    while not space.contains(space.one):
        step = consequence(space, gates)
        if step is None:
            return True
        row, number = step
        if number == 1:
            stats.single += 1
        else:
            stats.pair += 1
        space.add(row)
    return False


def packing(space: Space, gates: list[Gate]) -> list[Plane]:
    """A maximal family of planes forming a direct sum in the quotient."""
    work = space.copy()
    packed = []
    for u, v, _ in gates:
        if affine(work, u, v) is None:
            packed.append((u, v))
            work.add(u)
            work.add(v)
    return packed


def lines(u: Form, v: Form) -> tuple[Form, Form, Form]:
    return u, v, u ^ v


def projections(space: Space, gates: list[Gate], packed: list[Plane]):
    """Stream nonzero projections onto packed blocks, one block at a time."""
    full = space.copy()
    for u, v in packed:
        full.add(u)
        full.add(v)
    requirements = []
    for j, (u, v, _) in enumerate(gates, len(packed)):
        if affine(space, u, v) is not None:
            continue
        # Each plane meets the packed span in either a line or the whole plane.
        inside = [a for a in lines(u, v) if truth(full, a) is not None]
        assert len(inside) in (1, 3)
        requirements.append((j, inside))
    for i, block in enumerate(packed):
        others = space.copy()
        for k, (u, v) in enumerate(packed):
            if k != i:
                others.add(u)
                others.add(v)
        reps = (space.zero, *lines(*block))

        def index(row: Form) -> int:
            return next(j for j, z in enumerate(reps) if truth(others, row ^ z) is not None)

        for j, inside in requirements:
            a = index(inside[0])
            if len(inside) == 1:
                if a:
                    yield j, i, (0, a, a, a)
            else:
                b = index(inside[1])
                if a or b:
                    yield j, i, (0, a, b, a ^ b)


def tight_cover(space: Space, gates: list[Gate], packed: list[Plane]) -> list[Form] | None:
    """Find a cover of dimension len(packed), or certify that none exists."""
    labels = choose(len(packed) + len(gates), lambda: projections(space, gates, packed),
                    stream=isinstance(space, Sparse))
    if labels is None:
        return None
    return [lines(u, v)[labels[i] - 1] for i, (u, v) in enumerate(packed)]


def cover(space: Space, gates: list[Gate], stats: Stats, approximate: bool) -> list[Form]:
    """2-approximate by packing, or minimize dimension by iterative deepening."""
    root = packing(space, gates)
    stats.packing = len(root)
    fallback = [row for plane in root for row in plane]
    if approximate:
        return fallback
    work = space.copy()
    stack: list[tuple[tuple[Form, Form, Form], int]] = []
    for limit in range(len(root), len(fallback)):
        while True:
            stats.cover_nodes += 1
            packed = packing(work, gates) if stack else root
            lower = len(stack) + len(packed)
            if not packed:
                return [choices[j] for choices, j in stack]
            if lower == limit:
                stats.tight_checks += 1
                tail = tight_cover(work, gates, packed)
                if tail is not None:
                    return [choices[j] for choices, j in stack] + tail
            elif lower < limit:
                options = lines(*packed[0])
                stack.append((options, 0))
                work.add(options[0])
                continue
            while stack:
                choices, j = stack.pop()
                work.pop()
                if j < 2:
                    stack.append((choices, j + 1))
                    work.add(choices[j + 1])
                    break
            else:
                break
    return fallback


def solve(f: Formula, *, sparse: bool = False, recognize: bool = True,
          approximate: bool = False, stats: Stats | None = None) -> bool:
    """Use fresh optional counters for each call. No external solver."""
    if stats is None:
        stats = Stats()
    if recognize:
        decision = decide_flow(f.clauses)
        if decision is not None:
            stats.flow = True
            return decision
    space, gates = compile_system(f, sparse)
    stats.products = len(gates)
    if not saturate(space, gates, stats):
        return False
    basis = cover(space, gates, stats, approximate)
    stats.dimension = len(basis)
    for bits in product((0, 1), repeat=len(basis)):
        stats.cells += 1
        current = space.copy()
        for row, bit in zip(basis, bits):
            current.add(row ^ (space.one if bit else space.zero))
        for u, v, z in gates:
            a = affine(current, u, v)
            assert a is not None
            current.add(z ^ a)
            if current.contains(current.one):
                break
        else:
            return True
    return False


def main() -> None:
    import argparse
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sparse", action="store_true", help="slow linear-word rank implementation")
    parser.add_argument("--no-flow", action="store_true", help="skip the flow recognizer")
    parser.add_argument("--approximate", action="store_true", help="2-approximate the cover only")
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    stats = Stats()
    try:
        f = parse(sys.stdin.buffer.read())
    except ValueError as e:
        parser.error(str(e))
    answer = solve(f, sparse=args.sparse, recognize=not args.no_flow,
                   approximate=args.approximate, stats=stats)
    print(report(answer, stats) if args.stats else ("SAT" if answer else "UNSAT"))


def report(answer: bool, stats: Stats) -> str:
    return " ".join(("SAT" if answer else "UNSAT", *(str(int(v)) for v in vars(stats).values())))


if __name__ == "__main__":
    main()
