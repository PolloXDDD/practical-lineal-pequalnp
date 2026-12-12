"""Iterative counterpart of formal/Search.lean. Exponential in the worst case."""
import sys
from dataclasses import dataclass

if __package__:
    from .dimacs import Formula, parse
else:
    from dimacs import Formula, parse


def _decimal(value: int) -> str:
    # The counters are diagnostic only. Even enormous ones avoid CPython's
    # configurable limit on the size of an int-to-decimal conversion.
    digits: list[str] = []
    while value:
        value, digit = divmod(value, 10)
        digits.append(chr(48 + digit))
    return "".join(reversed(digits)) or "0"


@dataclass(slots=True)
class Counts:
    nodes: int = 0
    clauses: int = 0
    literals: int = 0
    flips: int = 0

    def __str__(self) -> str:
        return " ".join(map(_decimal, (self.nodes, self.clauses, self.literals, self.flips)))


def solve(formula: Formula, counts: Counts | None = None) -> bool:
    """Decide a parsed formula. If supplied, replace counts with this run's events."""
    if counts is not None:
        counts.nodes = counts.clauses = counts.literals = counts.flips = 0
    values = bytearray(formula.variables)
    depth = 0
    while True:
        if counts is not None:
            counts.nodes += 1
        pending = False
        conflict = False
        for clause in formula.clauses:
            if counts is not None:
                counts.clauses += 1
            unknown = False
            satisfied = False
            for lit in clause:
                if counts is not None:
                    counts.literals += 1
                index = abs(lit) - 1
                if index >= depth:
                    unknown = True
                elif values[index] == (lit > 0):
                    satisfied = True
                    break
            if not satisfied:
                if not unknown:
                    conflict = True
                    break
                pending = True

        if conflict:
            # Discard exhausted right subtrees, then enter the nearest untried one.
            while depth and values[depth - 1]:
                depth -= 1
            if depth == 0:
                return False
            values[depth - 1] = 1
            if counts is not None:
                counts.flips += 1
        elif not pending:
            return True
        else:
            values[depth] = 0
            depth += 1


def main(args: list[str]) -> int:
    if args not in ([], ["--counts"]):
        print("usage: python3 -m reference.prefix [--counts] < input.cnf", file=sys.stderr)
        return 2
    counts = Counts() if args else None
    try:
        formula = parse(sys.stdin.buffer.read())
        answer = "SAT" if solve(formula, counts) else "UNSAT"
    except ValueError as error:
        print(f"invalid input: {error}", file=sys.stderr)
        return 2
    print(answer if counts is None else f"{answer} {counts}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
