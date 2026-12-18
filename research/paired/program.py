"""Recognize a ring of paired XORs on the ordinary scalar word machine."""
from functools import lru_cache

from ..word.program import Program, assemble as base
from ..word.vm import execute as interpret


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

    def read(reg="x"):
        emit("read32", reg, "i")
        emit("add", "i", "i", 4)

    def require(x, y):
        emit("eq", "test", x, y)
        emit("bz", "test", "build")

    def known(expected, name, closing=False):
        read()
        if closing:
            emit("eq", "test", "x", 4)
            emit("bnz", "test", "wrap")
        emit("eq", "test", "x", expected)
        emit("bnz", "test", name + "_done")
        require("x", 1)
        emit("mov", "y", expected)
        label(name + "_chunks")
        read()
        emit("sub", "test", "x", "y")
        emit("and", "test", "test", 0x7fffffff)
        emit("bnz", "test", "build")
        emit("shr", "y", "y", 31)
        emit("shr", "test", "x", 31)
        emit("bnz", "test", name + "_chunks")
        emit("bnz", "y", "build")
        label(name + "_done")

    def param(j):
        name = "p" + str(j)
        read("head")
        if j == 0:
            emit("bz", "head", "build")
            emit("eq", "extended", "head", 1)
            emit("bz", "extended", name + "_head")
            read("head")
            emit("mov", "saved", "i")
            label(name + "_tail")
            read()
            emit("shr", "test", "x", 31)
            emit("bnz", "test", name + "_tail")
            label(name + "_head")
            emit("and", "test", "head", 2)
            emit("bnz", "test", "build")
            emit("and", "base", "head", 0xfffffffe)
        else:
            emit("bz", "extended", name + "_head")
            require("head", 1)
            read("head")
            emit("mov", "ref", "saved")
            label(name + "_tail")
            read()
            emit("read32", "old", "ref")
            emit("add", "ref", "ref", 4)
            require("x", "old")
            emit("shr", "test", "x", 31)
            emit("bnz", "test", name + "_tail")
            label(name + "_head")
            if j == 4:
                emit("and", "test", "head", 0xfffffffe)
                require("test", "base")
            else:
                require("head", "fliphead" if j % 4 in (1, 2) else "samehead")
        if j in (0, 4):
            emit("mov", "samehead", "head")
            emit("and", "sign", "head", 1)
            emit("add", "total", "total", "sign")
            emit("add", "fliphead", "base", 1)
            emit("sub", "fliphead", "fliphead", "sign")

    label("entry")
    emit("mov", "i", 0)
    emit("mov", "w", 2)
    emit("mov", "total", 0)
    emit("bz", "n", "yes")
    label("pair")
    emit("add", "negw", "w", 1)
    emit("add", "z", "w", 2)
    emit("add", "negz", "z", 1)
    for j in range(8):
        label("clause" + str(j))
        emit("eq", "test", "i", "n")
        emit("bnz", "test", "build")
        if j == 4:
            emit("add", "z", "z", 4)
        known("negw" if j % 4 >= 2 else "w", "w" + str(j))
        known("negz" if j % 2 else "z", "z" + str(j), j == 4)
        if j == 4:
            emit("add", "negz", "z", 1)
        param(j)
        read()
        emit("bnz", "x", "build")

    emit("eq", "test", "z", 4)
    emit("bnz", "test", "finish")
    emit("add", "w", "w", 4)
    emit("jump", "pair")

    label("wrap")
    emit("mov", "z", 4)
    emit("jump", "z4_done")
    label("finish")
    require("i", "n")
    emit("and", "test", "total", 1)
    emit("bnz", "test", "no")
    label("yes")
    emit("out", 1)
    emit("halt")
    label("no")
    emit("out", 0)
    emit("halt")

    # Link to the exact continuation. No information about previous
    # matches is given to that search. All operands are symbolic.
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
    return interpret(data, assemble, 10, modulo_sub=True)


if __name__ == "__main__":
    print("\n".join(assemble().listing()))
