"""Scalar word-program interpreter. The host's diagnostics are outside its state."""
from dataclasses import dataclass
from functools import lru_cache
from struct import unpack_from
import sys

from .program import assemble


@dataclass(frozen=True)
class Run:
    answer: bool
    steps: int
    work: int
    nodes: int
    hits: tuple[int, ...]

    @property
    def direct(self):
        return self.nodes == 0


@lru_cache(maxsize=1)
def compile_code(build=assemble):
    p = build()
    reg = p.registers
    result = []
    # A source is either a register index or -(1+constant).
    def src(x):
        return reg[x] if isinstance(x, str) else -1 - x
    for ins in p.code:
        match ins:
            case ["jump", label]:
                result.append(("jump", p.labels[label], 0, 0))
            case ["bz" | "bnz" as op, r, label]:
                result.append((op, reg[r], p.labels[label], 0))
            case ["out" | "jumpreg" as op, r]:
                result.append((op, src(r), 0, 0))
            case ["halt"]:
                result.append(("halt", 0, 0, 0))
            case [op, dst, a]:
                result.append((op, reg[dst], src(a), 0))
            case [op, dst, a, b]:
                result.append((op, reg[dst], src(a), src(b)))
            case _:
                raise ValueError(ins)
    return tuple(result)


def execute(data: bytes, build=assemble, direct_overhead=8, *, modulo_sub=False) -> Run:
    """Execute a fixed program on valid binary streams.

    Defaults assert the earlier first-pass bound and check for wraparound.
    Programs with a separate path ledger can set direct_overhead=None.
    Set modulo_sub=True to enable deliberate unsigned modular subtraction.
    """
    n = len(data)
    p = build()
    code = compile_code(build)
    w = max(64, (256 * (n + 2) - 1).bit_length())
    top = (1 << w) - 1
    r = [0] * len(p.registers)
    r[p.registers["n"]] = n
    mem = {}
    hits = [0] * len(code)
    pc, answer = 0, None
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
        elif op == "jumpreg":
            pc = r[x]
        elif op == "jump":
            pc = x
        elif op == "read32":
            addr = r[y]
            if addr + 4 > n or addr & 3:
                raise ValueError("invalid read")
            r[x] = unpack_from("<I", data, addr)[0]
        elif op == "store":
            mem[r[x]] = r[y] if y >= 0 else -1-y
        elif op == "load":
            r[x] = mem[r[y]]
        elif op == "out":
            a = r[x] if x >= 0 else -1-x
            if answer is not None or a not in (0, 1):
                raise ValueError("invalid output")
            answer = bool(a)
        elif op == "halt":
            if answer is None:
                raise ValueError("no output")
            break
        else:
            a = r[y] if y >= 0 else -1-y
            b = r[z] if z >= 0 else -1-z
            if op == "mov":
                u = a
            elif op == "add":
                u = a + b
            elif op == "sub":
                u = (a - b) & top if modulo_sub else a - b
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
                    raise ValueError("shift too large")
                u = a >> b if op == "shr" else a << b
            else:
                raise ValueError(op)
            if not 0 <= u <= top:
                raise OverflowError((pc - 1, u))
            r[x] = u
    result = Run(answer, sum(hits), len(mem), hits[p.labels["node"]], tuple(hits))
    if mem and max(mem) >= 26 * n + 15:
        raise AssertionError("space bound failed")
    if direct_overhead is not None and result.direct and (result.work or result.steps > 2 * n + direct_overhead):
        raise AssertionError("direct bound failed")
    return result


if __name__ == "__main__":
    from .format import decode
    raw = sys.stdin.buffer.read()
    decode(raw)  # Reject malformed files in this CLI, outside the valid-file theorem.
    run = execute(raw)
    print("SAT" if run.answer else "UNSAT")
    print(f"bytes={len(raw)} steps={run.steps} budget={2*len(raw)+10} work={run.work} "
          f"search_nodes={run.nodes}", file=sys.stderr)
