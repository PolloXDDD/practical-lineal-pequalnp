"""Reproduce the sensitivity construction and finite checks in README.md.

Standard library only. This generates and independently checks specific test
cases. It is neither a general SAT front end nor an implementation of the RAM.
"""

import argparse
import itertools
import sys
from dataclasses import dataclass


@dataclass(frozen=True)
class Digit:
    offset: int
    index: int
    positive: bool
    leading: bool


@dataclass(frozen=True)
class Instance:
    raw: bytes
    names: tuple[bytes, ...]
    digits: tuple[Digit, ...]


def base(d: int) -> int:
    return 2 * d * d + 6 * d + 12 + len(str(d + 1))


def generate(d: int, extra: int = 0) -> Instance:
    """Each extra pair of bytes extends both uses of a name by one digit."""
    if d < 1 or not (0 <= extra <= 6 * d + 1):
        raise ValueError("need d >= 1 and 0 <= extra <= 6*d+1")
    extended, final_lf = divmod(extra, 2)
    names = tuple(
        b"1" * j + b"2" + b"1" * (d - 1 - j + min(3, max(0, extended - 3 * j)))
        for j in range(d)
    )
    raw = bytearray(b"p cnf " + b"9" * (d + 3) + b" " + str(d + 1).encode() + b"\n")
    digits = []

    def occurrence(j: int, positive: bool) -> None:
        if not positive:
            raw.extend(b"-")
        for k, byte in enumerate(names[j]):
            digits.append(Digit(len(raw), j, positive, k == 0))
            raw.append(byte)
        raw.extend(b" ")

    occurrence(0, True)
    raw.extend(b"0\n")
    for j in range(d - 1):
        occurrence(j, False)
        occurrence(j + 1, True)
        raw.extend(b"0\n")
    occurrence(d - 1, False)
    raw.extend(b"0\n" if final_lf else b"0")
    return Instance(bytes(raw), names, tuple(digits))


def at_size(n: int) -> Instance:
    if n < base(4):
        raise ValueError(f"need n >= {base(4)}")
    d = 4
    while base(d + 1) <= n:
        d += 1
    return generate(d, n - base(d))


Literal = tuple[bytes, bool]
Formula = tuple[tuple[Literal, ...], ...]


def parse(raw: bytes) -> Formula:
    """Separate validation for the generated one-clause-per-line profile."""
    header, *body = raw.splitlines()
    p, cnf, largest, count = header.split()
    assert raw.isascii() and (p, cnf) == (b"p", b"cnf")
    assert largest.isdigit() and largest[0] != 48
    assert count.isdigit() and int(count) == len(body)
    clauses = []
    for line in body:
        *literals, zero = line.split()
        assert zero == b"0" and 1 <= len(literals) <= 2
        clause = []
        for literal in literals:
            name = literal.removeprefix(b"-")
            assert name.isdigit() and name[0] != 48
            assert (len(name), name) <= (len(largest), largest)
            clause.append((name, literal == name))
        assert len({name for name, _ in clause}) == len(clause)
        assert sum(positive for _, positive in clause) <= 1
        clauses.append(tuple(clause))
    assert len(set(clauses)) == len(clauses)
    return tuple(clauses)


def models(formula: Formula, values: dict[bytes, bool]) -> bool:
    return all(any(values[name] == sign for name, sign in c) for c in formula)


def exhaustive(formula: Formula) -> bool:
    variables = sorted({name for clause in formula for name, _ in clause})
    for bits in itertools.product((False, True), repeat=len(variables)):
        if models(formula, dict(zip(variables, bits))):
            return True
    return False


def checked_mutation(x: Instance, pos: Digit, byte: int) -> Formula:
    raw = x.raw
    j = pos.offset
    assert byte != raw[j]
    mutated = raw[:j] + bytes([byte]) + raw[j + 1:]
    assert len(mutated) == len(raw)
    formula = parse(mutated)
    (new,) = {v for clause in formula for v, _ in clause} - set(x.names)
    values = {v: i < pos.index + int(not pos.positive) for i, v in enumerate(x.names)}
    values[new] = pos.positive
    assert models(formula, values)
    return formula


def check_base(x: Instance) -> Formula:
    d = len(x.names)
    formula = parse(x.raw)
    assert len(x.digits) == 2 * sum(map(len, x.names))
    assert len({p.offset for p in x.digits}) == len(x.digits)
    assert len(x.raw) - len(x.digits) == 6 * d + 12 + len(str(d + 1)) + int(x.raw.endswith(b"\n"))
    assert not exhaustive(formula)
    return formula


def check_all_alternatives() -> None:
    mutations = 0
    deletions = 0
    for d in range(1, 9):
        x = generate(d)
        assert len(x.raw) == base(d)
        formula = check_base(x)
        for i in range(len(formula)):
            assert exhaustive(formula[:i] + formula[i + 1:])
            deletions += 1
        for p in x.digits:
            for b in b"0123456789":
                if b != x.raw[p.offset] and not (p.leading and b == 48):
                    assert exhaustive(checked_mutation(x, p, b))
                    mutations += 1
    print(f"d=1..8, base lengths. Truth tables verified 8 UNSAT, {deletions} SAT "
          f"clause deletions, {mutations} SAT single-digit substitutions.")


def check_lengths() -> None:
    mutations = 0
    start, end = base(4), base(12) - 1
    for n in range(start, end + 1):
        x = at_size(n)
        assert len(x.raw) == n
        check_base(x)
        for p in x.digits:
            checked_mutation(x, p, ord("3"))
            mutations += 1
    print(f"n={start}..{end}, every byte length. Truth tables verified {end - start + 1} "
          f"UNSAT. Direct witnesses verified {mutations} SAT substitutions to 3.")


def check_collision() -> None:
    raw = b"p cnf 99 3\n11 0\n-11 12 0\n-12 0"
    # Both still use valid names. The one-byte change creates conflicting units.
    mutated = raw.replace(b"\n11 0", b"\n12 0")
    assert sum(a != b for a, b in zip(raw, mutated, strict=True)) == 1
    assert not exhaustive(parse(raw)) and not exhaustive(parse(mutated))
    print("Negative control verified. A collision can preserve UNSAT.")


def witnesses() -> None:
    print("Arithmetic lower bounds only, no large strings materialized. R=32.")
    print("P d n sensitive lower_bound budget excess")
    r = 32
    for p in (1, 8, 32, 64, 128, 1024, 10**6):
        d = 4 * p + r + 256
        n = base(d)
        s = 2 * d * d
        q = 2 * s - r - 256
        lower = q + (q + p - 1) // p - 1
        budget = 2 * n + 10
        assert q * (p + 1) > (budget + 1) * p and lower > budget
        print(p, d, n, s, lower, budget, lower - budget)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=int, metavar="N",
                        help="write a single unmodified N-byte chain to stdout for N >= 69")
    args = parser.parse_args()
    if args.emit is not None:
        sys.stdout.buffer.write(at_size(args.emit).raw)
    else:
        if not __debug__:
            raise SystemExit("Assertions are required. Run without -O.")
        check_collision()
        check_all_alternatives()
        check_lengths()
        witnesses()
