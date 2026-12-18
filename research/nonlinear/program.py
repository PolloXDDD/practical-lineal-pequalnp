"""Generate the charged ring recognizer next to the unmodified word solver."""
from functools import lru_cache

from research.word.program import Program, assemble as base

CUTOFF = 4096
DIGIT = 10
RADIX = 1 << DIGIT


@lru_cache(maxsize=1)
def assemble() -> Program:
    prev = base()
    p = Program(list(prev.code), dict(prev.labels), dict(prev.registers))

    def op(*ins):
        p.code.append(ins)

    def label(name):
        if name in p.labels:
            raise ValueError(name)
        p.labels[name] = len(p.code)

    def read(dst):
        op("read32", dst, "i")
        op("add", "i", "i", 4)

    def check(expected):
        read("word")
        if expected != 0:
            op("eq", "test", "word", expected)
            op("bz", "test", "entry")
        else:
            op("bnz", "word", "entry")

    # The program's initial pc is 'ring'. The old program is left at
    # 0 so all its computed jump destinations remain exact.
    label("ring")
    op("and", "test", "n", 255)
    op("bnz", "test", "entry")
    op("bz", "n", "yes")
    op("shr", "g", "n", 8)
    op("lt", "test", "g", 2)
    op("bnz", "test", "entry")
    op("mov", "zero", 0)
    op("mov", "one", 1)
    op("mov", "i", 0)
    label("clearlinear")
    op("store", "i", "zero")
    op("add", "i", "i", 1)
    op("lt", "test", "i", "g")
    op("bnz", "test", "clearlinear")
    op("mov", "i", 0)
    op("mov", "wire", 2)
    op("mov", "odd", 0)
    op("mov", "bias", 0)
    op("mov", "outptr", "g")
    op("add", "dst", "g", "g")
    label("gate")
    op("add", "right", "wire", 8)
    op("add", "outptr", "outptr", 1)
    op("lt", "test", "outptr", "dst")
    op("bnz", "test", "nowrap")
    op("mov", "right", 2)
    label("nowrap")
    op("add", "rightN", "right", 1)
    read("left")
    op("and", "sign", "left", 1)
    op("add", "test", "wire", "sign")
    op("eq", "test", "left", "test")
    op("bz", "test", "entry")
    op("sub", "inv", "one", "sign")
    op("add", "leftN", "wire", "inv")
    op("bnz", "sign", "biasdone")
    op("sub", "bias", "one", "bias")
    label("biasdone")
    check("right")
    read("linear")
    op("and", "test", "linear", 7)
    op("eq", "test", "test", 6)
    op("bz", "test", "entry")
    op("shr", "addr", "linear", 3)
    op("lt", "test", "addr", "g")
    op("bz", "test", "entry")
    op("add", "linearN", "linear", 1)
    op("load", "old", "addr")
    op("sub", "odd", "odd", "old")
    op("sub", "new", "one", "old")
    op("add", "odd", "odd", "new")
    op("store", "addr", "new")
    read("p")
    check(0)
    check("left")
    check("right")
    check("linear")
    read("q")
    check(0)
    op("bz", "p", "entry")
    op("lt", "test", "p", "q")
    op("bz", "test", "entry")
    op("or", "test", "p", "q")
    op("and", "test", "test", 3)
    op("bnz", "test", "entry")
    op("add", "pN", "p", 1)
    op("add", "qN", "q", 1)
    op("shr", "key", "p", 2)
    op("shl", "key", "key", 30)
    op("shr", "test", "q", 2)
    op("or", "key", "key", "test")
    op("sub", "ptr", "outptr", 1)
    op("store", "ptr", "key")
    # The assembler statically unrolls exactly 54 remaining tokens.
    for r in range(2):
        for t in range(2):
            a, b = ("leftN", "left") if r ^ t else ("left", "leftN")
            z = "rightN" if r else "right"
            lin = "linearN" if t else "linear"
            if r or t:
                for name in ("p", "q"):
                    for expected in (a, z, lin, name, 0):
                        check(expected)
            for expected in (b, z, lin, "pN", "qN", 0):
                check(expected)
    op("add", "wire", "wire", 8)
    op("lt", "test", "outptr", "dst")
    op("bnz", "test", "gate")
    label("sort")
    op("bz", "bias", "yes")
    op("bnz", "odd", "yes")
    op("mov", "src", "g")
    op("lt", "test", "g", CUTOFF)
    op("bz", "test", "radix")
    op("mov", "width", 1)
    label("mergepass")
    op("mov", "l", "src")
    op("add", "last", "src", "g")
    op("mov", "outptr", "dst")
    label("pair")
    op("add", "mid", "l", "width")
    op("lt", "test", "mid", "last")
    op("bz", "test", "single")
    op("add", "end", "mid", "width")
    op("lt", "test", "end", "last")
    op("bnz", "test", "bounded")
    op("mov", "end", "last")
    label("bounded")
    op("mov", "j", "mid")
    label("compare")
    op("load", "a", "l")
    op("load", "b", "j")
    op("lt", "test", "a", "b")
    op("bnz", "test", "takeleft")
    op("store", "outptr", "b")
    op("add", "j", "j", 1)
    op("add", "outptr", "outptr", 1)
    op("lt", "test", "j", "end")
    op("bnz", "test", "compare")
    op("mov", "stop", "mid")
    op("jump", "copytail")
    label("takeleft")
    op("store", "outptr", "a")
    op("add", "l", "l", 1)
    op("add", "outptr", "outptr", 1)
    op("lt", "test", "l", "mid")
    op("bnz", "test", "compare")
    op("mov", "l", "j")
    op("mov", "stop", "end")
    op("jump", "copytail")
    label("single")
    op("mov", "end", "last")
    op("mov", "stop", "last")
    label("copytail")
    op("load", "a", "l")
    op("store", "outptr", "a")
    op("add", "outptr", "outptr", 1)
    op("add", "l", "l", 1)
    op("lt", "test", "l", "stop")
    op("bnz", "test", "copytail")
    op("mov", "l", "end")
    op("lt", "test", "l", "last")
    op("bnz", "test", "pair")
    op("mov", "tmp", "src")
    op("mov", "src", "dst")
    op("mov", "dst", "tmp")
    op("shl", "width", "width", 1)
    op("lt", "test", "width", "g")
    op("bnz", "test", "mergepass")
    op("jump", "verify")
    label("radix")
    op("add", "bins", "g", "dst")
    op("add", "binend", "bins", RADIX)
    op("mov", "shift", 0)
    label("radixpass")
    op("mov", "ptr", "bins")
    label("initcount")
    op("store", "ptr", "zero")
    op("add", "ptr", "ptr", 1)
    op("lt", "test", "ptr", "binend")
    op("bnz", "test", "initcount")
    op("mov", "i", "src")
    op("add", "end", "src", "g")

    def distribute(name, write):
        label(name)
        op("load", "key", "i")
        op("shr", "addr", "key", "shift")
        op("and", "addr", "addr", RADIX - 1)
        op("add", "addr", "bins", "addr")
        op("load", "val", "addr")
        if write:
            op("store", "val", "key")
        op("add", "val", "val", 1)
        op("store", "addr", "val")
        op("add", "i", "i", 1)
        op("lt", "test", "i", "end")
        op("bnz", "test", name)

    distribute("countkeys", False)
    op("mov", "ptr", "bins")
    op("mov", "pos", "dst")
    label("prefix")
    op("load", "val", "ptr")
    op("store", "ptr", "pos")
    op("add", "pos", "pos", "val")
    op("add", "ptr", "ptr", 1)
    op("lt", "test", "ptr", "binend")
    op("bnz", "test", "prefix")
    op("mov", "i", "src")
    distribute("scatter", True)
    op("mov", "tmp", "src")
    op("mov", "src", "dst")
    op("mov", "dst", "tmp")
    op("add", "shift", "shift", DIGIT)
    op("lt", "test", "shift", 60)
    op("bnz", "test", "radixpass")
    # No odd linear coefficient implies an even total number of gates.
    label("verify")
    op("add", "end", "src", "g")
    label("testpair")
    op("load", "a", "src")
    op("add", "src", "src", 1)
    op("load", "b", "src")
    op("eq", "test", "a", "b")
    op("bz", "test", "yes")
    op("add", "src", "src", 1)
    op("lt", "test", "src", "end")
    op("bnz", "test", "testpair")
    op("jump", "no")
    for opcode, *args in p.code[len(prev.code):]:
        if opcode in ("bz", "bnz", "jump"):
            if args.pop() not in p.labels:
                raise ValueError(opcode)
        for x in args:
            if isinstance(x, str):
                p.registers.setdefault(x, len(p.registers))
    return p


# Register numbers for the extension, in order. Names separated by
# | never need to be live at once. The old program keeps its own names.
SLOTS = """n i g wire|src odd|width|bins test bias|l|binend sign|ptr|last end|inv outptr
zero|mid one|j dst right|a|val rightN|b|pos left|stop leftN|tmp word|shift
linear linearN p|old q|new pN|addr qN key""".split()
LOCATION = {x: i for i, slot in enumerate(SLOTS) for x in slot.split("|")}


@lru_cache(maxsize=1)
def machine() -> Program:
    """Use the original processor's 25 physical registers throughout."""
    p = assemble()
    regs = base().registers
    names = {i: x for x, i in regs.items()}
    code = list(base().code)
    for op, *args in p.code[len(code):]:
        labels = [args.pop()] if op in ("bnz", "bz", "jump") else []
        actual = [names[LOCATION[x]] if isinstance(x, str) else x for x in args]
        code.append((op, *actual, *labels))
    return Program(code, p.labels, regs)


if __name__ == "__main__":
    print("\n".join(assemble().listing()))
