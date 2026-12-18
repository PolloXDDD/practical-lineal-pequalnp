"""Recognize the paired XOR ring in a valid word stream. No big integer IDs."""
from struct import unpack_from
import sys

from ..word.solver import continuation


def fast(data: bytes) -> bool | None:
    if not data:
        return True
    pos = total = 0
    w = 2
    while True:
        z = w + 2
        for row in range(8):
            if pos == len(data):
                return None
            if row == 4:
                z += 4
            for x in (w + ((row >> 1) & 1), z + (row & 1)):
                token, = unpack_from("<I", data, pos)
                pos += 4
                # A legal closing code only occurs in the second column.
                if row == 4 and token == 4 and x == z:
                    z = 4
                    continue
                if token == 1:
                    while True:
                        digit, = unpack_from("<I", data, pos)
                        pos += 4
                        if digit & 0x7fffffff != x & 0x7fffffff:
                            return None
                        x >>= 31
                        if not digit >> 31:
                            break
                    if x:
                        return None
                elif token != x:
                    return None
            head, = unpack_from("<I", data, pos)
            pos += 4
            if not row:
                if not head:
                    return None
                extended = head == 1
                if extended:
                    head, = unpack_from("<I", data, pos)
                    pos += 4
                    saved = pos
                    while True:
                        digit, = unpack_from("<I", data, pos)
                        pos += 4
                        if not digit >> 31:
                            break
                if head & 2:
                    return None
                base = head & ~1
            elif extended:
                if head != 1:
                    return None
                head, = unpack_from("<I", data, pos)
                pos += 4
                ref = saved
                while True:
                    digit, = unpack_from("<I", data, pos)
                    other, = unpack_from("<I", data, ref)
                    pos += 4
                    ref += 4
                    if digit != other:
                        return None
                    if not digit >> 31:
                        break
            if not row % 4:
                if head & ~1 != base:
                    return None
                first = head
                total += head & 1
            elif head != first ^ int(row % 4 in (1, 2)):
                return None
            end, = unpack_from("<I", data, pos)
            pos += 4
            if end:
                return None
        if z == 4:
            return not (total & 1) if pos == len(data) else None
        w += 4


def solve(data: bytes) -> bool:
    answer = fast(data)
    return continuation(data) if answer is None else answer


if __name__ == "__main__":
    from ..word.format import decode
    raw = sys.stdin.buffer.read()
    try:
        decode(raw)
    except ValueError as error:
        print(error, file=sys.stderr)
        raise SystemExit(2)
    print("SAT" if solve(raw) else "UNSAT")
