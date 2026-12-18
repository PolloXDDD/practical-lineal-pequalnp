"""Exact ring recognition and continuation on arbitrary valid word encodings."""
import struct
import sys

from research.word.solver import solve as fallback
from .program import CUTOFF, DIGIT, RADIX

GATE = struct.Struct("<64I")


def ordered(keys: list[int]) -> list[int]:
    n = len(keys)
    tmp = [0] * n
    if n < CUTOFF:
        width = 1
        while width < n:
            for left in range(0, n, 2 * width):
                mid = min(left + width, n)
                end = min(left + 2 * width, n)
                i, j = left, mid
                for pos in range(left, end):
                    if j == end or (i < mid and keys[i] < keys[j]):
                        tmp[pos] = keys[i]
                        i += 1
                    else:
                        tmp[pos] = keys[j]
                        j += 1
            tmp, keys = keys, tmp
            width *= 2
    else:
        for shift in range(0, 60, DIGIT):
            counts = [0] * RADIX
            for x in keys:
                counts[(x >> shift) & (RADIX-1)] += 1
            pos = 0
            for i in range(RADIX):
                counts[i], pos = pos, pos + counts[i]
            for x in keys:
                i = (x >> shift) & (RADIX-1)
                tmp[counts[i]] = x
                counts[i] += 1
            tmp, keys = keys, tmp
    return keys


def ring(data: bytes) -> bool | None:
    if not data:
        return True
    g, rem = divmod(len(data), GATE.size)
    if rem or g < 2:
        return None
    bits = bytearray(g)
    bias = 0
    keys = []
    for i, block in enumerate(GATE.iter_unpack(data)):
        a = 8 * i + 2
        z = 8 * ((i+1) % g) + 2
        left, t, p, q = block[0], block[2], block[3], block[8]
        if (left >> 1 != a >> 1 or t & 7 != 6 or t >> 3 >= g
                or not 0 < p < q or (p | q) & 3):
            return None
        bias ^= 1 ^ (left & 1)
        bits[t >> 3] ^= 1
        keys.append((p >> 2) << 30 | (q >> 2))
        for r in (0, 1):
            for u in (0, 1):
                x = left ^ r ^ u
                y = z | r
                v = t | u
                at = (r * 2 + u) * 16
                if block[at:at+16] != (x, y, v, p, 0, x, y, v, q, 0,
                                       x ^ 1, y, v, p+1, q+1, 0):
                    return None
    if not bias or any(bits):
        return True
    keys = ordered(keys)
    return any(keys[i] != keys[i+1] for i in range(0, g, 2))


def solve(data: bytes) -> bool:
    answer = ring(data)
    return fallback(data) if answer is None else answer


if __name__ == "__main__":
    from research.word.format import decode
    raw = sys.stdin.buffer.read()
    try:
        decode(raw)
    except ValueError as error:
        print(error, file=sys.stderr)
        raise SystemExit(2)
    print("SAT" if solve(raw) else "UNSAT")
