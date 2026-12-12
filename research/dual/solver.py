"""Direct six-name pass and complete continuation on valid byte streams."""
from struct import iter_unpack
import sys

from ..word.solver import continuation
from ..word.program import ALL
from .program import MASKS


def fast(data: bytes) -> bool | None:
    lower = upper = ALL
    clause, mixed = 0, False
    stream = iter(iter_unpack("<I", data))
    for x, in stream:
        if not x:
            lower &= clause
            if not mixed:
                upper &= clause
            clause, mixed = 0, False
            continue
        if x == 1:
            first, = next(stream)
            x = 12 + (first & 1)
            while next(stream)[0] >> 31:
                pass
            mixed = True
        elif x >= 14:
            mixed = True
            x = 12 + (x & 1)
        clause |= MASKS[(x >> 1) - 1] ^ (ALL if x & 1 else 0)
    return True if lower else (None if upper else False)


def solve(data: bytes) -> bool:
    result = fast(data)
    return continuation(data) if result is None else result


if __name__ == "__main__":
    from ..word.format import decode
    raw = sys.stdin.buffer.read()
    try:
        decode(raw)
    except ValueError as error:
        print(error, file=sys.stderr)
        raise SystemExit(2)
    print("SAT" if solve(raw) else "UNSAT")
