"""A binary stream of 32-bit literal codes, with a canonical long form."""
from collections.abc import Iterable
import struct

HIGH = 1 << 31
MASK = HIGH - 1
UINT32 = (1 << 32) - 1
ENTRY = struct.Struct("<I")


def encode(formula: Iterable[Iterable[int]]) -> bytes:
    """Signed nonzero identifiers. No header or artificial length padding."""
    out = bytearray()
    for clause in formula:
        for lit in clause:
            if not lit:
                raise ValueError("zero is the clause delimiter")
            code = 2 * abs(lit) + int(lit < 0)
            if code > UINT32:
                out.extend(ENTRY.pack(1))
                while code >= HIGH:
                    out.extend(ENTRY.pack((code & MASK) | HIGH))
                    code >>= 31
            out.extend(ENTRY.pack(code))
        out.extend(ENTRY.pack(0))
    return bytes(out)


def decode(data: bytes) -> list[list[int]]:
    """Test adapter. The charged program receives valid bytes directly."""
    if len(data) % 4:
        raise ValueError("partial input word")
    ins = iter(ENTRY.iter_unpack(data))
    formula, clause = [], []
    for code, in ins:
        if code == 0:
            formula.append(clause)
            clause = []
            continue
        if code == 1:
            code = shift = 0
            for digit, in ins:
                code |= (digit & MASK) << shift
                shift += 31
                if digit < HIGH:
                    if not digit or code <= UINT32:
                        raise ValueError("noncanonical long code")
                    break
            else:
                raise ValueError("unterminated long code")
        clause.append(-(code >> 1) if code & 1 else (code >> 1))
    if clause:
        raise ValueError("missing final delimiter")
    return formula
