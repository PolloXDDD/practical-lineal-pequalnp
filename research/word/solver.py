"""Exact two-sided word search for valid binary CNFs. Standalone implementation."""
from struct import iter_unpack
import sys

from .program import ALL, LOW, POS, UP


def basic(x: int) -> int:
    return POS[(x >> 1) - 1] ^ (ALL if x & 1 else 0)


def fast(data: bytes) -> bool | None:
    live, clause = ALL, 0
    for x, in iter_unpack("<I", data):
        if x == 1:
            return None
        if x == 0:
            live &= clause
            if not live:
                return False
            clause = 0
        elif x < 12:
            clause |= basic(x)
        else:
            clause |= UP | basic(10 + (x & 1))
    return True if live & LOW else None


def normalize(data: bytes) -> tuple[list[int], int]:
    # Path keys are whole 32-bit chunks. Long names can share a prefix
    # with a single-word name. Keep a separate terminal id at every node.
    src = iter(iter_unpack("<I", data))
    children = [[0, 0, 0]]
    tape, k = [], 0
    for x, in src:
        if not x:
            tape.append(0)
            continue
        long = x == 1
        if long:
            x, = next(src)
        sign = x & 1
        x -= sign
        node = 0
        while True:
            more = long and x >> 31
            for _ in range(32):
                digit = x & 1
                if not children[node][digit]:
                    children[node][digit] = len(children)
                    children.append([0, 0, 0])
                node = children[node][digit]
                x >>= 1
            if not more:
                break
            x, = next(src)
        if not children[node][2]:
            k += 1
            children[node][2] = k
        tape.append(2 * children[node][2] + sign)
    return tape, k


def solve(data: bytes) -> bool:
    """Valid input as defined by MODEL.md. True means satisfiable."""
    answer = fast(data)
    if answer is not None:
        return answer
    return continuation(data)


def continuation(data: bytes) -> bool:
    """Exact continuation shared by word front ends on valid inputs."""
    tape, k = normalize(data)
    assigned = bytearray(max(5, k) + 1)
    depth = 5
    while True:
        live, clause = ALL, 0
        for x in tape:
            if x == 0:
                live &= clause
                if not live:
                    break
                clause = 0
            elif x < 12:
                clause |= basic(x)
            elif x >> 1 > depth:
                clause |= UP if x & 1 else ALL
            elif assigned[x >> 1] != (x & 1):
                clause = ALL
        if live & LOW:
            return True
        if live:
            depth += 1
            assigned[depth] = 0
        else:
            while depth > 5 and assigned[depth]:
                depth -= 1
            if depth == 5:
                return False
            assigned[depth] = 1


if __name__ == "__main__":
    from .format import decode
    raw = sys.stdin.buffer.read()
    try:
        decode(raw)
    except ValueError as error:
        print(error, file=sys.stderr)
        raise SystemExit(2)
    print("SAT" if solve(raw) else "UNSAT")
