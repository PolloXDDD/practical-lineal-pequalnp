"""Python reference for the charged product pass on valid binary CNF."""
from struct import unpack_from
import sys

from ..word.solver import continuation


def fast(data: bytes) -> bool | None:
    i, n = 0, len(data)

    def read():
        nonlocal i
        x, = unpack_from("<I", data, i)
        i += 4
        if x != 1:
            return x
        value = shift = 0
        while True:
            chunk, = unpack_from("<I", data, i)
            i += 4
            value |= (chunk & 0x7fffffff) << shift
            if value > n:
                return 1  # mismatch. A canonical final chunk is nonzero.
            if chunk < (1 << 31):
                return value
            shift += 31
            if shift >= n.bit_length():
                return 1

    g = 0
    while i < n:
        p = i
        x = read()
        if x != 8*g+2:
            # At the start of a negative row the first code must be compact.
            if not g or x not in (3, 5, 7, 9):
                return None
            i = p
            break
        for offset in (4, 6, 8, 0):
            if read() != (8*g+offset if offset else 0):
                return None
        g += 1
    else:
        return True

    if ((n-i) >> (2*g)) < (i//4-g+4):
        while i < n:
            for j in range(g):
                if read() - (8*j+3) not in (0, 2, 4, 6):
                    return None
            if read():
                return None
        return True

    digits = bytearray(g)
    while i < n:
        for j, d in enumerate(digits):
            if read() != 8*j+3+2*d:
                return None
        if read():
            return None
        j = g
        while j and digits[j-1] == 3:
            j -= 1
            digits[j] = 0
        if not j:
            return False
        digits[j-1] += 1
    return None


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
