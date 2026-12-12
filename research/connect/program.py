"""Assemble the six-variable sliding program for the scalar word RAM."""
from functools import lru_cache

from ..word.program import ALL, LOW, Program, assemble as original

RADIX_MASK = (1 << 31) - 1
CUTOFF = 336
LANES = 8  # fixed instruction unrolling, no vector operations


def truth_mask(d: int) -> int:
    """Program literal for offset d, ordered from the oldest bit to the newest."""
    return sum(1 << j for j in range(64) if ((j >> (5 - d // 2)) ^ d) & 1)


@lru_cache(maxsize=1)
def assemble() -> Program:
    p = Program([], {}, {"n": 0})

    def emit(*ins):
        p.code.append(ins)

    def label(name):
        if name in p.labels:
            raise ValueError(name)
        p.labels[name] = len(p.code)

    def read():
        emit("read32", "x", "i")
        emit("add", "i", "i", 4)

    def project(reg):
        # The high and low halves differ only in the oldest assignment bit.
        emit("shr", "tmp", reg, 32)
        emit("or", reg, reg, "tmp")
        emit("and", reg, reg, LOW)
        # Spread bit j to 2*j. At each step, separate blocks in half.
        for shift in (16, 8, 4, 2, 1):
            emit("shl", "tmp", reg, shift)
            emit("or", reg, reg, "tmp")
            emit("and", reg, reg, ALL // ((1 << shift) + 1))
        emit("shl", "tmp", reg, 1)
        emit("or", reg, reg, "tmp")

    def slide(head, resume):
        # d >= 12 here. Accept just the next name.
        emit("lt", "test", "d", 14)
        emit("bz", "test", "build")
        emit("add", "base", "base", 2)
        emit("sub", "d", "d", 2)
        if not head:
            emit("and", "clause", "clause", "models")
            project("clause")
        project("models")
        emit("jump", resume)

    # A very short stream cannot amortize the twelve stores. A static
    # register-only table in the instruction layout handles names 1..6.
    def small_scan():
        read()
        emit("bz", "x", "small_end")
        emit("lt", "test", "x", 14)
        emit("bz", "test", "window")
        emit("shl", "target", "x", 3)
        emit("jumpreg", "target")

    label("entry")
    emit("lt", "test", "n", CUTOFF)
    emit("bz", "test", "window")
    emit("mov", "i", 0)
    emit("mov", "models", ALL)
    emit("mov", "clause", 0)
    emit("bnz", "n", "small_next")
    label("yes")
    emit("out", 1)
    emit("halt")
    label("escape")
    emit("jump", "window")
    label("small_next")
    small_scan()
    for x in range(2, 14):
        if len(p.code) != 8 * x:
            raise ValueError("fixed jump target moved")
        label("literal" + str(x))
        emit("or", "clause", "clause", truth_mask(x - 2))
        small_scan()
    label("small_end")
    emit("and", "models", "models", "clause")
    emit("bz", "models", "no")
    emit("mov", "clause", 0)
    emit("lt", "test", "i", "n")
    emit("bnz", "test", "small_next")
    emit("out", 1)
    emit("halt")

    label("window")
    emit("mov", "i", 0)
    emit("read32", "x", "i")
    emit("bz", "x", "no")
    emit("mov", "models", ALL)
    emit("mov", "link", 0)
    for d in range(12):
        if d:
            emit("add", "link", "link", 1)
        emit("mov", "mask", truth_mask(d))
        emit("store", "link", "mask")
    emit("eq", "test", "x", 1)
    emit("bnz", "test", "start_long")
    emit("mov", "base", 2)
    emit("lt", "test", "x", 14)
    emit("bnz", "test", "short_head")
    emit("and", "base", "x", 0xfffffffe)

    def token(long, name, head):
        mode = "long" if long else "short"
        pos = "head" if head else "body"
        label(name)
        read()
        if long:
            emit("eq", "test", "x", 1)
            emit("bz", "test", f"exit_long_{pos}")
            label(name + "_payload")
            read()
            emit("sub", "d", "x", "base")
            emit("and", "d", "d", RADIX_MASK)
            emit("lt", "test", "d", 12)
            emit("bz", "test", f"slide_long_{pos}")
            label(name + "_accept")
            # Compare with a candidate that fits a register. No reconstruction
            # of a very long identifier, even on inputs that leave this path.
            emit("add", "expect", "base", "d")
            emit("shr", "expect", "expect", 31)
            label(name + "_digit")
            read()
            emit("sub", "tmp", "x", "expect")
            emit("and", "tmp", "tmp", RADIX_MASK)
            emit("bnz", "tmp", "build")
            emit("shr", "expect", "expect", 31)
            emit("shr", "x", "x", 31)
            emit("bnz", "x", name + "_digit")
            emit("bnz", "expect", "build")
        else:
            label(name + "_code")
            emit("sub", "d", "x", "base")
            emit("lt", "test", "d", 12)
            emit("bz", "test", f"exit_{mode}_{pos}")
            label(name + "_accept")
        if head:
            emit("load", "clause", "d")
        else:
            emit("load", "mask", "d")
            emit("or", "clause", "clause", "mask")

    def scan(long):
        mode = "long" if long else "short"
        token(long, mode + "_head", True)
        for j in range(LANES):
            token(long, mode + "_body" + str(j), False)
        label(mode + "_repeat")
        emit("jump", mode + "_body0")

    def delimiter(mode):
        label(mode + "_end")
        emit("and", "models", "models", "clause")
        emit("lt", "test", "i", "n")
        emit("bnz", "test", mode + "_head")
        emit("bz", "models", "no")
        emit("out", 1)
        emit("halt")

    scan(False)
    for pos, stem in (("head", "head"), ("body", "body0")):
        label("exit_short_" + pos)
        emit("bz", "x", "no" if pos == "head" else "short_end")
        emit("eq", "test", "x", 1)
        emit("bnz", "test", "long_" + stem + "_payload")
        slide(pos == "head", "short_" + stem + "_accept")
    delimiter("short")

    label("start_long")
    emit("mov", "base", 1 << 32)
    scan(True)
    for pos, stem in (("head", "head"), ("body", "body0")):
        label("exit_long_" + pos)
        emit("bz", "x", "no" if pos == "head" else "long_end")
        emit("jump", "short_" + stem + "_code")
        label("slide_long_" + pos)
        slide(pos == "head", "long_" + stem + "_accept")
    delimiter("long")

    label("no")
    emit("out", 0)
    emit("halt")
    base = original()
    start = base.labels["build"]
    for name, pc in base.labels.items():
        if pc >= start:
            label_pc = len(p.code) + pc - start
            if name in p.labels:
                raise ValueError(name)
            p.labels[name] = label_pc
    p.code.extend(base.code[start:])
    for op, *args in p.code:
        if op in ("bz", "bnz", "jump"):
            dest = args.pop()
            if dest not in p.labels:
                raise ValueError(dest)
        for reg in args:
            if isinstance(reg, str):
                p.registers.setdefault(reg, len(p.registers))
    return p


if __name__ == "__main__":
    print("\n".join(assemble().listing()))
