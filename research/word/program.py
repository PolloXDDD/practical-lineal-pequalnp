"""Generate a fixed program, independently of the input. One row per operation."""
from dataclasses import dataclass
from functools import lru_cache

ALL = 0xFFFFFFFFFFFFFFFF
LOW = 0x00000000FFFFFFFF
UP = 0xFFFFFFFF00000000
# Low and high halves each contain a 5-variable truth table, in binary order.
POS = (0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC, 0xF0F0F0F0F0F0F0F0,
       0xFF00FF00FF00FF00, 0xFFFF0000FFFF0000)


@dataclass
class Program:
    code: list[tuple]
    labels: dict[str, int]
    registers: dict[str, int]

    def listing(self):
        labels = {pc: name for name, pc in self.labels.items()}
        for pc, instr in enumerate(self.code):
            if pc in labels:
                yield labels[pc] + ":"
            yield f"  {pc:3}  " + " ".join(str(x) for x in instr)


@lru_cache(maxsize=1)
def assemble() -> Program:
    """Python loops below generate static code. None run on an input-dependent size."""
    program = Program([], {}, {"n": 0})
    code = program.code

    def emit(*ins):
        code.append(ins)

    def label(name):
        if name in program.labels:
            raise ValueError(name)
        program.labels[name] = len(code)

    def scan():
        emit("read32", "x", "i")
        emit("add", "i", "i", 4)
        emit("bz", "x", "endclause")
        emit("lt", "test", "x", 12)
        emit("bz", "test", "outside")
        emit("shl", "target", "x", 3)
        emit("jumpreg", "target")

    label("entry")
    emit("mov", "i", 0)
    emit("mov", "models", ALL)
    emit("mov", "clause", 0)
    emit("bnz", "n", "next")
    label("yes")
    emit("out", 1)
    emit("halt")
    label("no")
    emit("out", 0)
    emit("halt")
    label("escape")
    emit("jump", "build")
    label("next")
    scan()
    for x in range(2, 12):
        if len(code) != 8 * x:
            raise RuntimeError("jump layout changed")
        mask = POS[(x >> 1) - 1] ^ (ALL if x & 1 else 0)
        label(f"literal{x}")
        emit("or", "clause", "clause", mask)
        scan()
    label("outside")
    emit("and", "sign", "x", 1)
    emit("bnz", "sign", "negative")
    emit("or", "clause", "clause", UP | (LOW & POS[4]))
    scan()
    label("negative")
    emit("or", "clause", "clause", UP | (LOW & ~POS[4]))
    scan()
    label("endclause")
    emit("and", "models", "models", "clause")
    emit("bz", "models", "no")
    emit("mov", "clause", 0)
    emit("lt", "test", "i", "n")
    emit("bnz", "test", "next")
    emit("and", "test", "models", LOW)
    emit("bnz", "test", "yes")

    # Exact continuation. No information from the fast path is trusted here.
    # Tape occupies [0,n). Tail assignments use [n,2n). Trie starts at 2n.
    label("build")
    emit("mov", "i", 0)
    emit("mov", "end", 0)
    emit("mov", "k", 0)
    emit("mov", "zero", 0)
    emit("mov", "one", 1)
    emit("add", "root", "n", "n")
    emit("mov", "free", "root")
    for _ in range(3):
        emit("store", "free", "zero")
        emit("add", "free", "free", 1)

    label("parse")
    emit("read32", "x", "i")
    emit("add", "i", "i", 4)
    emit("bz", "x", "put")
    emit("mov", "node", "root")
    emit("eq", "long", "x", 1)
    emit("bz", "long", "first")
    emit("read32", "x", "i")
    emit("add", "i", "i", 4)
    label("first")
    emit("and", "sign", "x", 1)
    emit("sub", "x", "x", "sign")
    label("limb")
    # Each 32-bit word includes the marker bit, if present. Only the
    # sign bit of the first word was removed. Paths can be prefixes.
    emit("shr", "more", "x", 31)
    emit("mov", "left", 32)
    label("trie")
    emit("and", "bit", "x", 1)
    emit("shr", "x", "x", 1)
    emit("add", "link", "node", "bit")
    emit("load", "node", "link")
    emit("bnz", "node", "known")
    emit("mov", "node", "free")
    emit("store", "link", "node")
    for _ in range(3):
        emit("store", "free", "zero")
        emit("add", "free", "free", 1)
    label("known")
    emit("sub", "left", "left", 1)
    emit("bnz", "left", "trie")
    emit("and", "more", "more", "long")
    emit("bz", "more", "terminal")
    emit("read32", "x", "i")
    emit("add", "i", "i", 4)
    emit("jump", "limb")
    label("terminal")
    emit("add", "link", "node", 2)
    emit("load", "id", "link")
    emit("bnz", "id", "number")
    emit("add", "k", "k", 1)
    emit("mov", "id", "k")
    emit("store", "link", "id")
    label("number")
    emit("shl", "x", "id", 1)
    emit("or", "x", "x", "sign")
    label("put")
    emit("store", "end", "x")
    emit("add", "end", "end", 1)
    emit("lt", "test", "i", "n")
    emit("bnz", "test", "parse")
    # First five distinct names, regardless of their original IDs.
    # Store both polarities after the trie. This table is explicitly built.
    emit("mov", "table", "free")
    for x in range(2, 12):
        mask = POS[(x >> 1) - 1] ^ (ALL if x & 1 else 0)
        emit("add", "link", "table", x)
        emit("mov", "mask", mask)
        emit("store", "link", "mask")
    emit("mov", "depth", 5)

    label("node")
    emit("mov", "i", 0)
    emit("mov", "models", ALL)
    emit("mov", "clause", 0)
    label("visit")
    emit("load", "x", "i")
    emit("add", "i", "i", 1)
    emit("bz", "x", "delimiter")
    emit("lt", "test", "x", 12)
    emit("bz", "test", "tail")
    emit("add", "link", "table", "x")
    emit("load", "mask", "link")
    emit("or", "clause", "clause", "mask")
    emit("jump", "visit")
    label("tail")
    emit("shr", "id", "x", 1)
    emit("and", "sign", "x", 1)
    emit("lt", "test", "depth", "id")
    emit("bnz", "test", "unknown")
    emit("add", "link", "n", "id")
    emit("load", "val", "link")
    emit("eq", "test", "val", "sign")
    emit("bnz", "test", "visit")
    label("hit")
    emit("mov", "clause", ALL)
    emit("jump", "visit")
    label("unknown")
    emit("bz", "sign", "hit")
    emit("or", "clause", "clause", UP)
    emit("jump", "visit")
    label("delimiter")
    emit("and", "models", "models", "clause")
    emit("bz", "models", "backtrack")
    emit("mov", "clause", 0)
    emit("lt", "test", "i", "end")
    emit("bnz", "test", "visit")
    emit("and", "test", "models", LOW)
    emit("bnz", "test", "yes")
    # If the two halves disagree, some unassigned tail variable remains.
    emit("add", "depth", "depth", 1)
    emit("add", "link", "n", "depth")
    emit("store", "link", "zero")
    emit("jump", "node")
    label("backtrack")
    emit("eq", "test", "depth", 5)
    emit("bnz", "test", "no")
    emit("add", "link", "n", "depth")
    emit("load", "val", "link")
    emit("bz", "val", "flip")
    emit("sub", "depth", "depth", 1)
    emit("jump", "backtrack")
    label("flip")
    emit("store", "link", "one")
    emit("jump", "node")

    for instr in code:
        _, *args = instr
        if instr[0] in ("bnz", "bz", "jump"):
            dest = args.pop()
            if dest not in program.labels:
                raise ValueError(dest)
        for x in args:
            if isinstance(x, str):
                program.registers.setdefault(x, len(program.registers))
    return program


if __name__ == "__main__":
    print("\n".join(assemble().listing()))
