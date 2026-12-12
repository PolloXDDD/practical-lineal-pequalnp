"""Generate the affine tensor obstruction as DIMACS without a SAT solver.

All exponential searches here construct or check finite *inputs*. They are
not subroutines of the candidate SAT algorithm. Bit i encodes coordinate i.
"""

from __future__ import annotations

import argparse
import random
import sys
from dataclasses import dataclass
from typing import Iterable, Iterator


def bits(word: int) -> Iterator[int]:
    """Zero-based indices of the set bits, in increasing order."""
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def parity(word: int) -> int:
    return word.bit_count() & 1


def reduce_row(word: int, pivots: dict[int, int]) -> int:
    while word:
        i = word.bit_length() - 1
        if i not in pivots:
            break
        word ^= pivots[i]
    return word


def echelon(rows: Iterable[int]) -> dict[int, int]:
    pivots: dict[int, int] = {}
    for row in rows:
        word = reduce_row(row, pivots)
        if word:
            pivots[word.bit_length() - 1] = word
    return pivots


def independent_minimal_checks(checks: list[int]) -> tuple[int, ...]:
    """Split checks into disjoint minimal supports and retain a basis."""
    dual = echelon(checks)
    basis: dict[int, int] = {}
    kept: list[int] = []
    pending = checks.copy()
    while pending:
        row = pending.pop()
        value = reduce_row(row, basis)
        if not value:
            continue
        sub = (row - 1) & row
        while sub and reduce_row(sub, dual):
            sub = (sub - 1) & row
        if sub:
            pending.extend([sub, row ^ sub])
        else:
            basis[value.bit_length() - 1] = value
            kept.append(row)
    return tuple(kept)


@dataclass(frozen=True)
class Code:
    # One mask per original site. A deleted (identically zero) site has mask 0.
    sites: tuple[int, ...]
    rows: tuple[int, ...]

    @classmethod
    def make(cls, length: int, checks: list[int]) -> Code:
        if length < 0 or any(row < 0 or row >> length for row in checks):
            raise ValueError("bad parity dimensions")
        dual = echelon(checks)
        sites = []
        size = 0
        for i in range(length):
            if reduce_row(1 << i, dual):
                sites.append(1 << size)
                size += 1
            else:
                sites.append(0)
        # Retained sites have disjoint singleton masks.
        reduced = [sum(sites[i] for i in bits(row)) for row in checks]
        return cls(tuple(sites), independent_minimal_checks(reduced))

    @property
    def size(self) -> int:
        return sum(bool(site) for site in self.sites)

    @property
    def dim(self) -> int:
        return self.size - len(self.rows)

    def words(self, syndrome: int = 0) -> list[int]:
        """All vectors of this syndrome in order of their free bits."""
        if syndrome < 0 or syndrome >> len(self.rows):
            raise ValueError("invalid syndrome")
        pivots: dict[int, int] = {}
        for i, row in enumerate(self.rows):
            # Bit 0 of an augmented row is the right side.
            word = reduce_row((row << 1) | ((syndrome >> i) & 1), pivots)
            if word < 2:
                raise ValueError("dependent parity rows")
            pivots[word.bit_length() - 1] = word
        words = [1]
        for i in range(1, self.size + 1):
            if i in pivots:
                words = [v | (parity(v & pivots[i]) << i) for v in words]
            else:
                words += [v | (1 << i) for v in words]
        return [v >> 1 for v in words]

    def compact_form(self, mask: int, basis: list[int]) -> int:
        return sum(parity(mask & word) << i for i, word in enumerate(basis))


def sample_code(length: int, rng: random.Random, attempts: int = 100) -> Code:
    """Use the nine random partitions in the proof and check the distance."""
    if length < 10 or length % 10:
        raise ValueError("length must be a positive multiple of ten")
    order = list(range(length))
    for _ in range(attempts):
        rows = []
        for _ in range(9):
            rng.shuffle(order)
            for i in range(0, length, 10):
                rows.append(sum(1 << j for j in order[i:i + 10]))
        original = Code.make(length, rows)
        if all(32 * word.bit_count() > length for word in original.words() if word):
            return Code.make(length, rows + [1])
    raise RuntimeError("no suitable code within the configured attempts")


@dataclass(frozen=True)
class Instance:
    code: Code
    forms: tuple[tuple[int, int], ...]

    def graph(self) -> list[int]:
        m = self.code.dim
        return [i | (sum((parity(x & a) & parity(x & b)) << j
                         for j, (a, b) in enumerate(self.forms)) << m)
                for i, x in enumerate(self.code.words())]

    def proper_quads(self) -> int:
        """Count ordered proper parallelograms via the linear derivative."""
        m = self.code.dim
        words = self.code.words()
        basis = [words[1 << i] for i in range(m)]
        pairs = [(self.code.compact_form(a, basis), self.code.compact_form(b, basis))
                 for a, b in self.forms]
        count = 0
        for h in range(1, 1 << m):
            rank = len(echelon(((b if parity(a & h) else 0) ^
                                (a if parity(b & h) else 0)) for a, b in pairs))
            count += (1 << (m - rank)) - 2  # omit v=0 and v=h
        return count << m


def sample_instance(length: int, seed: int, attempts: int = 100) -> Instance:
    rng = random.Random(seed)
    code = sample_code(length, rng, attempts)

    def form() -> int:
        mask = 0
        for _ in range(68):
            mask ^= rng.choice(code.sites)
        return mask

    count = (7 * code.dim + 3) // 4
    for _ in range(attempts):
        instance = Instance(code, tuple((form(), form()) for _ in range(count)))
        if instance.proper_quads() ** 8 <= 1 << (15 * code.dim):
            return instance
    raise RuntimeError("no suitable quadratic map within the configured attempts")


@dataclass(frozen=True)
class Gate:
    op: str
    a: int
    b: int
    out: int | None
    group: str
    syndrome: int


class Network:
    """Two guarded circuits. All DIMACS identifiers and wire IDs start at 1."""

    def __init__(self, instance: Instance):
        self.instance = instance
        size = instance.code.size
        g, h, t = size + 1, size + 2, size + 3
        self.size = t
        self.gates: list[Gate] = []
        self.clauses: list[tuple[int, ...]] = []
        self.owner: list[int] = []
        total = 0
        for i, row in enumerate(instance.code.rows):
            total ^= row
            ids = [j + 1 for j in bits(row)]
            value = ids[0]
            for j in ids[1:-1]:
                value = self.gate("xor", value, j, "row", 1 << i)
            self.gate("eq", value, ids[-1], "row", 1 << i)

        outputs = []
        for copy in range(2):
            acc = t
            for left, right in instance.forms:
                a, b = g, h
                for j in bits(left):
                    a = self.gate("xor", a, j + 1, "input")
                for j in bits(right):
                    b = self.gate("xor", b, j + 1, "input")
                y = self.gate("and", a, b, "product")
                acc = self.gate("xor", acc, y, "sum")
            if copy:
                for j in bits(total):
                    acc = self.gate("xor", acc, j + 1, "syndrome")
            outputs.append(acc)
        self.gate("ne", *outputs, "final")

    def gate(self, op: str, a: int, b: int, group: str, syndrome: int = 0) -> int:
        if op in ("xor", "and"):
            self.size += 1
            y = self.size
            if op == "xor":
                clauses = [(a, b, -y), (a, -b, y), (-a, b, y), (-a, -b, -y)]
            else:
                clauses = [(-a, -b, y), (a, -y), (b, -y)]
        elif op in ("eq", "ne"):
            y = 0  # terminal check with no output
            clauses = [(a, -b), (-a, b)] if op == "eq" else [(a, b), (-a, -b)]
        else:
            raise ValueError(op)
        self.clauses.extend(clauses)
        self.owner.extend([len(self.gates)] * len(clauses))
        self.gates.append(Gate(op, a, b, y or None, group, syndrome))
        return y

    def dimacs(self, omit: int | None = None) -> str:
        if omit is not None and not 0 <= omit < len(self.clauses):
            raise ValueError("omit is a zero-based clause index")
        lines = [f"p cnf {self.size} {len(self.clauses) - int(omit is not None)}"]
        lines.extend(" ".join(map(str, clause)) + " 0"
                     for i, clause in enumerate(self.clauses) if i != omit)
        return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, default=40,
                        help="original partition length (multiple of 10, exponential checks)")
    parser.add_argument("--seed", type=int, default=20261212)
    parser.add_argument("--omit", type=int, default=None, help="delete one zero-based clause")
    args = parser.parse_args()
    instance = sample_instance(args.length, args.seed)
    net = Network(instance)
    data = net.dimacs(args.omit)
    print(f"m={instance.code.dim} M={len(instance.forms)} "
          f"quads={instance.proper_quads()} bytes={len(data)} "
          f"expected={'UNSAT' if args.omit is None else 'SAT'}", file=sys.stderr)
    sys.stdout.buffer.write(data.encode("ascii"))


if __name__ == "__main__":
    main()
