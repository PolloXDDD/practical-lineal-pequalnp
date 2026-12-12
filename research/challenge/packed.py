"""Instruction trace on eight-byte input cells. Only the stated promise applies."""
from dataclasses import dataclass

# All constants enter registers via explicit mov instructions.
CODE = (
    ("mov", "one", 1),                         # 0
    ("mov", "three", 3),
    ("mov", "seven", 7),
    ("mov", "eight", 8),
    ("mov", "all", 0xffffffffffffffff),
    ("and", "odd", "n", "one"),                # 5
    ("bnz", "odd", 10),
    ("mov", "pattern", 0x3120312031203120),
    ("mov", "first", 0x3120310a32203131),
    ("jump", 12),
    ("mov", "pattern", 0x2031203120312031),    # 10
    ("mov", "first", 0x203120310a322031),
    ("sub", "last", "n", "eight"),             # 12
    ("shr", "i", "last", "three"),
    ("and", "shift", "last", "seven"),
    ("sub", "shift", "seven", "shift"),        # 15
    ("shl", "shift", "shift", "three"),
    ("shr", "mask", "all", "shift"),
    ("load", "x", "i"),                        # 18
    ("sub", "i", "i", "one"),
    ("bz", "i", 32),                           # 20
    ("xor", "x", "x", "pattern"),
    ("and", "x", "x", "mask"),
    ("bnz", "x", 37),
    ("load", "x", "i"),                        # 24
    ("sub", "i", "i", "one"),
    ("bz", "i", 30),
    ("xor", "x", "x", "pattern"),
    ("bnz", "x", 37),
    ("jump", 24),
    ("xor", "x", "x", "first"),                # 30
    ("jump", 34),
    ("xor", "x", "x", "first"),                # 32
    ("and", "x", "x", "mask"),
    ("bnz", "x", 37),                          # 34
    ("out", "x"),
    ("halt",),
    ("out", "one"),                            # 37
    ("halt",),
)


@dataclass(frozen=True)
class Trace:
    answer: bool
    steps: int
    loads: int


def execute(data: bytes) -> Trace:
    """Interpret each operation on a resident file. No promise validation."""
    n = len(data)
    if n < 19:
        raise ValueError("outside the promise")
    width = max(64, (256 * (n + 2) - 1).bit_length())
    top = (1 << width) - 1
    pc = steps = loads = 0
    answer = None
    reg = {"n": n}
    while steps < 2 * n + 10:
        op, *args = CODE[pc]
        steps += 1
        pc += 1
        if op == "mov":
            reg[args[0]] = args[1]
        elif op == "jump":
            pc = args[0]
        elif op in ("bz", "bnz"):
            if (reg[args[0]] == 0) == (op == "bz"):
                pc = args[1]
        elif op == "load":
            dest, addr = args
            i = reg[addr] * 8  # scaling is part of the physical input layout
            if i + 8 > n:
                raise RuntimeError("load touches an incomplete input cell")
            reg[dest] = int.from_bytes(data[i:i + 8], "little")
            loads += 1
        elif op == "out":
            value = reg[args[0]]
            if value not in (0, 1) or answer is not None:
                raise RuntimeError("invalid output")
            answer = bool(value)
        elif op == "halt":
            if answer is None:
                raise RuntimeError("halt without an answer")
            return Trace(answer, steps, loads)
        else:
            dest, left, right = args
            a, b = reg[left], reg[right]
            if op in ("shl", "shr") and b >= width:
                raise RuntimeError("illegal shift")
            if op == "sub":
                value = a - b
            elif op == "and":
                value = a & b
            elif op == "xor":
                value = a ^ b
            elif op == "shl":
                value = a << b
            elif op == "shr":
                value = a >> b
            else:
                raise RuntimeError("unknown instruction")
            reg[dest] = value & top
    raise RuntimeError("time cap exceeded")
