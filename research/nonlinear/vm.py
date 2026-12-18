"""Execute every instruction, including control transfers to the word solver."""
from dataclasses import dataclass
from functools import lru_cache
import struct
import sys

from .program import machine


@lru_cache(maxsize=1)
def compile_code():
    p = machine()
    compiled = []

    def src(x):
        return p.registers[x] if isinstance(x, str) else ~x

    for instr in p.code:
        match instr:
            case ["halt"]:
                compiled.append(("halt", 0, 0, 0))
            case ["out" | "jumpreg" as op, x]:
                compiled.append((op, src(x), 0, 0))
            case ["jump", target]:
                compiled.append(("jump", p.labels[target], 0, 0))
            case ["bz" | "bnz" as op, x, target]:
                compiled.append((op, src(x), p.labels[target], 0))
            case [op, x, y]:
                compiled.append((op, src(x), src(y), 0))
            case [op, x, y, z]:
                compiled.append((op, src(x), src(y), src(z)))
    return tuple(compiled)


@dataclass(frozen=True)
class Run:
    answer: bool
    steps: int
    work: int
    hits: tuple[int, ...]

    @property
    def direct(self):
        return not self.hits[machine().labels["entry"]]


def execute(data: bytes) -> Run:
    p = machine()
    code = compile_code()
    n = len(data)
    w = max(64, (256 * (n + 2) - 1).bit_length())
    top = (1 << w) - 1
    mem = {}
    hits = [0] * len(code)
    r = [0] * len(p.registers)
    r[p.registers["n"]] = n
    pc, answer = p.labels["ring"], None
    while True:
        op, x, y, z = code[pc]
        hits[pc] += 1
        pc += 1
        if op == "bz":
            if not r[x]:
                pc = y
        elif op == "bnz":
            if r[x]:
                pc = y
        elif op == "jump":
            pc = x
        elif op == "jumpreg":
            pc = r[x]
        elif op == "out":
            bit = r[x] if x >= 0 else ~x
            if answer is not None or bit not in (0, 1):
                raise ValueError("invalid output")
            answer = bool(bit)
        elif op == "halt":
            if answer is None:
                raise ValueError("missing output")
            break
        elif op == "read32":
            a = r[y]
            if a + 4 > n or a & 3:
                raise ValueError("invalid read")
            r[x] = struct.unpack_from("<I", data, a)[0]
        elif op == "load":
            r[x] = mem[r[y]]
        elif op == "store":
            mem[r[x]] = r[y] if y >= 0 else ~y
        else:
            a = r[y] if y >= 0 else ~y
            b = r[z] if z >= 0 else ~z
            if op == "mov":
                u = a
            elif op == "add":
                u = a + b
            elif op == "sub":
                u = a - b
            elif op == "eq":
                u = int(a == b)
            elif op == "lt":
                u = int(a < b)
            elif op == "and":
                u = a & b
            elif op == "or":
                u = a | b
            elif op in ("shr", "shl"):
                if b >= w:
                    raise OverflowError("invalid shift")
                u = a << b if op == "shl" else a >> b
            else:
                raise ValueError(op)
            if not 0 <= u <= top:
                raise OverflowError((pc - 1, u, w))
            r[x] = u
    run = Run(answer, sum(hits), len(mem), tuple(hits))
    if mem and max(mem) >= (n // 64 if run.direct else 26 * n + 15):
        raise AssertionError("workspace bound")
    if run.direct and run.steps > 2 * n + 10:
        raise AssertionError("direct time bound")
    return run


if __name__ == "__main__":
    from research.word.format import decode
    raw = sys.stdin.buffer.read()
    decode(raw)
    run = execute(raw)
    print("SAT" if run.answer else "UNSAT")
    print(f"bytes={len(raw)} steps={run.steps} budget={2 * len(raw) + 10} "
          f"work={run.work} ring={run.direct}", file=sys.stderr)
