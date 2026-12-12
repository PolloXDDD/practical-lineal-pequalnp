"""Executable instruction list for the *promised* packed-input experiment."""
from dataclasses import dataclass

# One operation per list entry. Integers in a mov are fixed program literals.
CODE = [
    ("mov", "one", 1),                  # 0
    ("mov", "three", 3),
    ("mov", "four", 4),
    ("mov", "mask", 0x0202020202020202),
    ("mov", "seen", 0),
    ("mov", "seven", 7),
    ("sub", "last", "n", "one"),
    ("shr", "i", "last", "three"),
    ("and", "shift", "last", "seven"),
    ("sub", "shift", "seven", "shift"),
    ("shl", "shift", "shift", "three"),  # 10
    ("load", "x", "i"),
    ("shl", "x", "x", "shift"),
    ("jump", 15),
    ("load", "x", "i"),                  # 14
    ("shr", "bits", "x", "four"),        # 15
    ("and", "bits", "x", "bits"),
    ("and", "bits", "bits", "mask"),
    ("and", "both", "seen", "bits"),
    ("bnz", "both", 28),
    ("or", "seen", "seen", "bits"),      # 20
    ("sub", "i", "i", "one"),
    ("bnz", "i", 14),
    ("sub", "t", "seen", "one"),
    ("and", "t", "t", "seen"),
    ("bnz", "t", 28),
    ("out", "t"),                         # 26
    ("halt",),
    ("out", "one"),                       # 28
    ("halt",),
]


@dataclass(frozen=True)
class Run:
    answer: bool
    cost: int
    loads: int


def execute(data: bytes, slack: int = 0xFF) -> Run:
    """Interpret the model. Python's simulation time is unrelated to cost.

    Input is already laid out in consecutive little-endian eight-byte cells.
    'slack' selects arbitrary bytes outside the file in the final input cell.
    Valid only on the explicitly promised files in README.md.
    """
    n = len(data)
    if n < 17:
        raise ValueError("outside the promise")
    width = max(64, (256 * (n + 2) - 1).bit_length())
    top = (1 << width) - 1
    regs = {"n": n}
    pc = cost = loads = 0
    answer = None
    while cost <= 2 * n + 10:
        instr = CODE[pc]
        cost += 1
        pc += 1
        op, *args = instr
        if op == "mov":
            regs[args[0]] = args[1]
        elif op == "load":
            index = regs[args[1]]
            start = 8 * index
            if start >= n:
                raise RuntimeError("out of bounds")
            cell = data[start:start + 8].ljust(8, bytes([slack]))
            regs[args[0]] = int.from_bytes(cell, "little")
            loads += 1
        elif op == "jump":
            pc = args[0]
        elif op == "bnz":
            if regs[args[0]]:
                pc = args[1]
        elif op == "out":
            if answer is not None or regs[args[0]] not in (0, 1):
                raise RuntimeError("invalid output")
            answer = bool(regs[args[0]])
        elif op == "halt":
            if answer is None:
                raise RuntimeError("missing output")
            return Run(answer, cost, loads)
        else:
            a, b = regs[args[1]], regs[args[2]]
            if op in ("shr", "shl") and b >= width:
                raise RuntimeError("unrepresentable shift")
            if op == "sub":
                v = a - b
            elif op == "shr":
                v = a >> b
            elif op == "shl":
                v = a << b
            elif op == "and":
                v = a & b
            elif op == "or":
                v = a | b
            else:
                raise RuntimeError("unknown instruction")
            regs[args[0]] = v & top
    raise RuntimeError("instruction budget exceeded")
