"""Direct valid-stream implementation with explicit six-coordinate projection."""
from struct import iter_unpack
import sys

from ..word.solver import continuation
from ..word.program import ALL, LOW
from .program import CUTOFF, RADIX_MASK, truth_mask


def project(live: int) -> int:
    """Independent of the machine's shift/mask network."""
    keep = (live | (live >> 32)) & LOW
    return sum(3 << (2 * j) for j in range(32) if (keep >> j) & 1)


def fast(data: bytes) -> bool | None:
    if len(data) < CUTOFF:
        models, clause = ALL, 0
        for x, in iter_unpack("<I", data):
            if x == 1 or x >= 14:
                break
            if x:
                clause |= truth_mask(x - 2)
            else:
                models &= clause
                if not models:
                    return False
                clause = 0
        else:
            return True
    codes = iter_unpack("<I", data)
    first = int.from_bytes(data[:4], "little")
    base = (1 << 32) if first == 1 else (first & ~1) if first >= 14 else 2
    table = tuple(truth_mask(d) for d in range(12))
    models, clause = ALL, 0
    empty = True
    for x, in codes:
        if not x:
            if empty:
                return False
            models &= clause
            clause = 0
            empty = True
            continue
        if x == 1:
            low, = next(codes)
            d = (low - base) & RADIX_MASK
            if d >= 14:
                return None
            expected = (base + d) >> 31
            while True:
                digit, = next(codes)
                if (digit ^ expected) & RADIX_MASK:
                    return None
                expected >>= 31
                if digit <= RADIX_MASK:
                    break
            if expected:
                return None
        else:
            d = x - base
            if not 0 <= d < 14:
                return None
        if d >= 12:
            base += 2
            d -= 2
            if not empty:
                clause = project(models & clause)
            models = project(models)
        clause |= table[d]
        empty = False
    return bool(models)


def solve(data: bytes) -> bool:
    decision = fast(data)
    return continuation(data) if decision is None else decision


if __name__ == "__main__":
    from ..word.format import decode
    data = sys.stdin.buffer.read()
    try:
        decode(data)
    except ValueError as e:
        print(e, file=sys.stderr)
        raise SystemExit(2)
    print("SAT" if solve(data) else "UNSAT")
