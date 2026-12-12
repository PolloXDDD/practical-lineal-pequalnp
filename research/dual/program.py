"""Six-name program. Distinguish two clause states by the active reading loop."""
from functools import lru_cache

from ..word.program import ALL, POS, Program, assemble as previous
from ..word.vm import execute as run

MASKS = POS + (0xFFFFFFFF00000000,)


@lru_cache(maxsize=1)
def assemble():
    old = previous()
    p = Program([], {}, dict(old.registers))
    p.registers["upper"] = len(p.registers)

    def emit(*ins):
        p.code.append(ins)

    def label(name):
        if name in p.labels:
            raise ValueError(name)
        p.labels[name] = len(p.code)

    def align(pc):
        if len(p.code) > pc:
            raise ValueError("overlapping instructions")
        while len(p.code) < pc:
            emit("halt")  # reserved slots, unreachable from a valid execution

    def scan(mixed):
        emit("read32", "x", "i")
        emit("add", "i", "i", 4)
        emit("bz", "x", "mixed_end" if mixed else "core_end")
        emit("lt", "test", "x", 14)
        emit("bz", "test", "outside")
        emit("shl", "target", "x", 7 if mixed else 3)
        emit("jumpreg", "target")

    def literals(mixed):
        for x in range(2, 14):
            align(x << (7 if mixed else 3))
            label(("mixed" if mixed else "core") + str(x))
            mask = MASKS[(x >> 1) - 1] ^ (ALL if x & 1 else 0)
            emit("or", "clause", "clause", mask)
            scan(mixed)

    label("entry")
    emit("mov", "i", 0)
    emit("mov", "models", ALL)
    emit("mov", "upper", ALL)
    emit("mov", "clause", 0)
    emit("bnz", "n", "next")
    label("yes")
    emit("out", 1)
    emit("halt")
    align(8)
    label("escape")
    emit("jump", "longname")
    label("next")
    scan(False)
    literals(False)
    label("outside")
    emit("and", "sign", "x", 1)
    emit("bnz", "sign", "negative")
    label("positive")
    emit("or", "clause", "clause", MASKS[-1])
    scan(True)
    label("mixed_end")
    emit("and", "models", "models", "clause")
    emit("mov", "clause", 0)
    emit("lt", "test", "i", "n")
    emit("bnz", "test", "next")
    emit("jump", "finish")
    align(128)
    label("mixed_escape")
    emit("jump", "longname")
    label("no")
    emit("out", 0)
    emit("halt")
    label("negative")
    emit("or", "clause", "clause", ALL ^ MASKS[-1])
    scan(True)
    label("longname")
    # Valid long forms have at least two payload words. We need just the
    # sign of the first and the continuation bit in each later word.
    emit("read32", "x", "i")
    emit("add", "i", "i", 4)
    emit("and", "sign", "x", 1)
    label("more")
    emit("read32", "x", "i")
    emit("add", "i", "i", 4)
    emit("shr", "test", "x", 31)
    emit("bnz", "test", "more")
    emit("bnz", "sign", "negative")
    emit("jump", "positive")

    label("core_end")
    emit("and", "models", "models", "clause")
    emit("and", "upper", "upper", "clause")
    emit("mov", "clause", 0)
    emit("lt", "test", "i", "n")
    emit("bnz", "test", "next")
    label("finish")
    emit("bnz", "models", "yes")
    emit("bz", "upper", "no")
    emit("jump", "build")

    literals(True)
    # Relocate the original exact continuation, preserving symbolic labels.
    first = old.labels["build"]
    labels = {pc: name for name, pc in old.labels.items() if pc >= first}
    for pc in range(first, len(old.code)):
        if pc in labels:
            label(labels[pc])
        emit(*old.code[pc])

    for ins in p.code:
        op, *args = ins
        if op in ("bz", "bnz", "jump"):
            if args.pop() not in p.labels:
                raise ValueError(ins)
        if any(isinstance(a, str) and a not in p.registers for a in args):
            raise ValueError(ins)
    return p


def active():
    """Both halt instructions follow output. All other halt slots are holes."""
    p = assemble()
    return {pc for pc, op in enumerate(p.code)
            if op != ("halt",) or p.code[pc - 1][0] == "out"}


def listing():
    p = assemble()
    labels = {pc: name for name, pc in p.labels.items()}
    live = active()
    after = 0
    for pc in sorted(live):
        if after != pc:
            yield f"  {after}..{pc-1}  reserved (halt)"
        if pc in labels:
            yield labels[pc] + ":"
        yield f"  {pc:4}  " + " ".join(map(str, p.code[pc]))
        after = pc + 1


def execute(data):
    return run(data, assemble, 9)


if __name__ == "__main__":
    print("\n".join(listing()))
