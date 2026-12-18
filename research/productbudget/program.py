"""Generate the fixed product recognizer and link the general word search."""
from functools import lru_cache

from ..word.program import Program, assemble as base
from ..word.vm import execute as interpret

B = 1 << 31
MASK = (1 << 64) - 7  # all 64 bits except positions 1 and 2
K = 6


@lru_cache(maxsize=1)
def assemble():
    q = base()
    p = Program([], {}, dict(q.registers))

    def emit(*ins):
        p.code.append(ins)

    def label(name):
        if name in p.labels:
            raise ValueError(name)
        p.labels[name] = len(p.code)

    def read():
        emit("read32", "x", "i")
        emit("add", "i", "i", 4)

    def require(v, u):
        emit("eq", "test", v, u)
        emit("bz", "test", "build")

    def payload(name):
        label(name)
        read()
        emit("sub", "test", "x", "y")
        emit("and", "test", "test", B-1)
        emit("bnz", "test", "build")
        emit("shr", "y", "y", 31)
        emit("shr", "test", "x", 31)
        emit("bnz", "test", name)
        emit("bnz", "y", "build")

    def end_positive(dest):
        read()
        emit("bnz", "x", "build")
        emit("add", "g", "g", 1)
        emit("shr", "rem", "rem", 2)
        emit("eq", "test", "i", "n")
        emit("bnz", "test", "yes")
        emit("jump", dest)

    label("entry")
    emit("mov", "i", 0)
    emit("mov", "g", 0)
    emit("mov", "w", 2)
    emit("mov", "rem", "n")
    emit("bz", "n", "yes")
    for mode in ("compact", "extended"):
        label(mode)
        for t in range(4):
            read()
            emit("eq", "test", "x", "w" if mode == "compact" else 1)
            dest = mode+"_end" if not t else "build"
            if mode == "compact" and t == 3:
                dest = "transition"
            emit("bz", "test", dest)
            if not t:
                emit("add", "y", "w", 1)
                emit("store", "g", "y")
            if mode == "extended":
                emit("mov", "y", "w")
                payload("positive"+str(t))
            emit("add", "w", "w", 2)
        end_positive(mode)

    # A fourth literal may cross the 32-bit threshold. An escape for
    # any smaller expected value would violate the canonical encoding.
    label("transition")
    require("x", 1)
    emit("mov", "y", "w")
    payload("boundary")
    emit("add", "w", "w", 2)
    end_positive("extended")

    for mode in ("compact", "extended"):
        label(mode+"_end")
        emit("bz", "g", "build")
        emit("sub", "i", "i", 4)
        emit("bz", "rem", "short_"+mode)
        emit("shl", "shift", "g", 1)
        emit("sub", "r", "n", "i")
        emit("shr", "r", "r", "shift")
        emit("shr", "l", "i", 2)
        emit("sub", "l", "l", "g")
        emit("add", "l", "l", 4)
        emit("lt", "test", "r", "l")
        emit("bz", "test", "full_"+mode)
        label("short_"+mode)

        def check_digit(b, mask=MASK):
            emit("sub", "d", "x", b)
            emit("and", "test", "d", mask)
            emit("bnz", "test", "build")

        def compact_loop(test_bound):
            label("one_"+mode)
            read()
            check_digit("b")
            emit("add", "b", "b", 8)
            emit("lt", "test", "b", test_bound)
            emit("bnz", "test", "one_"+mode)

        if mode == "compact":
            emit("mov", "b", 3)
            compact_loop("w")
        else:
            # Buy the extra boundary checks by unrolling eight literals.
            for t in range(8):
                read()
                check_digit(3+8*t)
            emit("mov", "b", 67)
            compact_loop(2*B-5)
            read()
            emit("eq", "test", "x", 1)
            emit("bnz", "test", "escape")
            check_digit("b")
            emit("jump", "after_boundary")
            label("escape")
            read()
            require("x", B+1)
            read()
            require("x", 2)
            label("after_boundary")
            emit("mov", "mask", B-7)
            emit("mov", "b", 2*B+3)
            emit("lt", "test", "b", "w")
            emit("bz", "test", "end_extended")
            label("many")
            read()
            require("x", 1)
            read()
            check_digit("b", "mask")
            emit("and", "d", "d", 6)
            emit("add", "y", "b", "d")
            emit("shr", "y", "y", 31)
            payload("high")
            emit("add", "b", "b", 8)
            emit("lt", "test", "b", "w")
            emit("bnz", "test", "many")
            label("end_extended")
        read()
        emit("bnz", "x", "build")
        emit("eq", "test", "i", "n")
        emit("bz", "test", "short_"+mode)
        if mode == "compact":
            label("yes")
            emit("out", 1)
            emit("halt")
        else:
            emit("jump", "yes")

    # Compact complete product. Last six digits are retained in registers.
    label("full_compact")
    for g in range(1, K+1):
        emit("eq", "test", "g", g)
        emit("bnz", "test", "init"+str(g))
    for g in range(K+1, 0, -1):
        prefix = g > K
        tag = str(g)
        label("init"+tag)
        if prefix:
            emit("sub", "stop", "g", K)
        for j in range(min(g, K)):
            if prefix:
                emit("sub", "a"+str(j), "w", 7+8*j)
            else:
                emit("mov", "a"+str(j), 3+8*(g-1-j))
        label("row"+tag)
        emit("eq", "test", "i", "n")
        emit("bnz", "test", "build")
        if prefix:
            emit("mov", "j", 0)
            label("compare")
            emit("load", "y", "j")
            emit("add", "j", "j", 1)
            read()
            require("x", "y")
            emit("lt", "test", "j", "stop")
            emit("bnz", "test", "compare")
        for j in reversed(range(min(g, K))):
            read()
            require("x", "a"+str(j))
        read()
        emit("bnz", "x", "build")
        for j in range(min(g, K)):
            digit = "a"+str(j)
            emit("add", digit, digit, 2)
            if prefix:
                emit("and", "test", digit, 7)
                emit("eq", "test", "test", 3)
            else:
                emit("eq", "test", digit, 11+8*(g-1-j))
            emit("bz", "test", "row"+tag)
            emit("sub", digit, digit, 8)
        if not prefix:
            emit("jump", "no")
        else:
            label("carry")
            emit("sub", "j", "j", 1)
            emit("load", "y", "j")
            emit("add", "y", "y", 2)
            emit("and", "test", "y", 7)
            emit("eq", "test", "test", 3)
            emit("bnz", "test", "overflow")
            emit("store", "j", "y")
            emit("jump", "row"+tag)
            label("overflow")
            emit("sub", "y", "y", 8)
            emit("store", "j", "y")
            emit("bnz", "j", "carry")
            emit("jump", "no")

    # Very wide complete rows. Flatten the current expected row once,
    # then rebuild only the suffix changed by a carry.
    label("full_extended")
    emit("shl", "u", "g", 1)
    emit("mov", "j", 0)
    label("rebuild")
    emit("add", "v", "g", "j")
    emit("store", "v", "u")
    emit("load", "y", "j")
    emit("lt", "test", "y", 2*B)
    emit("bnz", "test", "final_word")
    emit("store", "u", 1)
    emit("add", "u", "u", 1)
    label("digits")
    emit("and", "x", "y", B-1)
    emit("or", "x", "x", B)
    emit("store", "u", "x")
    emit("add", "u", "u", 1)
    emit("shr", "y", "y", 31)
    emit("lt", "test", "y", B)
    emit("bz", "test", "digits")
    label("final_word")
    emit("store", "u", "y")
    emit("add", "u", "u", 1)
    emit("add", "j", "j", 1)
    emit("lt", "test", "j", "g")
    emit("bnz", "test", "rebuild")
    emit("eq", "test", "i", "n")
    emit("bnz", "test", "build")
    emit("mov", "limit", "u")
    emit("sub", "cut", "u", 8)
    emit("shl", "u", "g", 1)

    def match_word():
        read()
        emit("load", "y", "u")
        emit("add", "u", "u", 1)
        require("x", "y")

    label("block")
    emit("lt", "test", "u", "cut")
    emit("bz", "test", "rest")
    for _ in range(8):
        match_word()
    emit("jump", "block")
    label("rest")
    match_word()
    emit("lt", "test", "u", "limit")
    emit("bnz", "test", "rest")
    read()
    emit("bnz", "x", "build")
    label("long_carry")
    emit("sub", "j", "j", 1)
    emit("load", "y", "j")
    emit("add", "y", "y", 2)
    emit("and", "test", "y", 7)
    emit("eq", "test", "test", 3)
    emit("bnz", "test", "long_overflow")
    emit("store", "j", "y")
    emit("add", "v", "g", "j")
    emit("load", "u", "v")
    emit("jump", "rebuild")
    label("long_overflow")
    emit("sub", "y", "y", 8)
    emit("store", "j", "y")
    emit("bnz", "j", "long_carry")

    label("no")
    emit("out", 0)
    emit("halt")
    first = q.labels["build"]
    labels = {pc: name for name, pc in q.labels.items() if pc >= first}
    for pc in range(first, len(q.code)):
        if pc in labels:
            label(labels[pc])
        emit(*q.code[pc])
    for op, *args in p.code:
        if op in ("bz", "bnz", "jump"):
            dest = args.pop()
            if dest not in p.labels:
                raise ValueError(dest)
        for a in args:
            if isinstance(a, str):
                p.registers.setdefault(a, len(p.registers))
    return p


def execute(data):
    result = interpret(data, assemble, None, modulo_sub=True)
    if result.direct and result.steps > 2*len(data)+10:
        raise AssertionError("direct time bound failed")
    return result


if __name__ == "__main__":
    print("\n".join(assemble().listing()))
