"""A fixed SIMD front end and a disjoint copy of the scalar prefix program."""
from dataclasses import dataclass
from pathlib import Path
from functools import cache

from reference.ram import machine as scalar

MASK = 2**64 - 1
BYTE = 2**8 - 1
VZERO = (0,) * 8
PREFIX = scalar.assemble()
# The operand alphabet distinguishes scalar (s), 512-bit (v), mask (k),
# literal (i), and program-counter (p) positions. No computed jump.
TYPES = {
    "imm": "si", "copy": "ss", "shl": "sss", "shr": "sss",
    "sub": "sss", "lt": "sss", "add": "sss", "and": "sss",
    "andn": "sss", "or": "sss", "xor": "sss", "getk": "sk", "putk": "ks",
    "read64": "vs", "readmask": "vsk", "splat8": "vs", "splat64": "vs",
    "eq8": "kvv", "ge8": "kvv", "eq64": "kvv", "sub64": "vvv",
    "shr63": "vv", "mxor": "vkv", "vxor": "vvv", "vand": "vvv", "vor": "vvv",
    "bnz": "sp", "jump": "p", "out": "s", "halt": "",
}


def assemble():
    source = Path(__file__).with_name("stream.ram").read_text(encoding="ascii")
    code, labels, registers = [], {}, {"s": set(), "k": set(), "v": set()}
    for raw in source.splitlines():
        line = raw.partition("#")[0].strip()
        if not line:
            continue
        if line.endswith(":"):
            assert line[:-1] not in labels
            labels[line[:-1]] = len(code)
            continue
        op, *args = line.split()
        if op == "copy" and args[1].isdigit():
            op = "imm"
        for kind, arg in zip(TYPES[op], args, strict=True):
            if kind == "i":
                assert 0 <= int(arg) <= MASK
            elif kind != "p":
                registers[kind].add(arg)
        code.append((op, *args))
    assert len(set.union(*registers.values())) == sum(map(len, registers.values()))
    assert labels["prefix"] == len(code)
    return tuple(code), labels, registers


CODE, LABELS, REGS = assemble()


@dataclass
class Trace:
    answer: bool
    hits: list[int]
    fallback: scalar.Run | None
    full: int
    core: int

    @property
    def steps(self):
        return sum(self.hits) + (0 if self.fallback is None else self.fallback.steps)

    @property
    def loads(self):
        return self.hits[LABELS["masks"]]


def execute(data: bytes) -> Trace:
    """Valid inputs only. All instrumentation is outside the timed machine."""
    n = len(data)
    if n < 9:
        raise ValueError("too short for a valid DIMACS file")
    mask = (1 << max(64, scalar.width(n))) - 1
    r = {x: 0 for x in REGS["s"] | REGS["k"]}
    r["n"] = n
    v = dict.fromkeys(REGS["v"], VZERO)
    def passing(prefix):
        # Read-only inspection of lane histories after the packed program.
        return sum(1 << (8*g + lane) for g in range(4)
                   for lane, failed in enumerate(v[prefix + str(g)]) if not failed)

    hits = [0] * len(CODE)
    pc, answer = 0, None
    while pc < len(CODE):
        ins = CODE[pc]
        hits[pc] += 1
        pc += 1
        match ins:
            case "imm", x, y:
                r[x] = int(y)
            case "copy", x, y:
                r[x] = r[y]
            case "lt", x, y, z:
                r[x] = int(r[y] < r[z])
            case "sub", x, y, z:
                r[x] = (r[y] - r[z]) & mask
            case "add", x, y, z:
                r[x] = (r[y] + r[z]) & mask
            case "and", x, y, z:
                r[x] = r[y] & r[z]
            case "andn", x, y, z:
                r[x] = ~r[y] & r[z]
            case "or", x, y, z:
                r[x] = r[y] | r[z]
            case "xor", x, y, z:
                r[x] = r[y] ^ r[z]
            case ("shl" | "shr") as op, x, y, z:
                if r[z] >= mask.bit_length():
                    raise ArithmeticError("illegal shift")
                r[x] = (r[y] << r[z]) & mask if op == "shl" else r[y] >> r[z]
            case ("putk" | "getk"), x, y:
                r[x] = r[y] & MASK
            case "read64", x, y:
                assert r[y] + 64 <= n
                v[x] = data[r[y]:r[y] + 64]
            case "readmask", x, y, k:
                # Only addresses with mask bit 1 are accessed.
                v[x] = bytes(data[r[y] + i] if (r[k] >> i) & 1 else 0 for i in range(64))
            case "splat8", x, y:
                v[x] = bytes([r[y] & BYTE]) * 64
            case "splat64", x, y:
                v[x] = (r[y] & MASK,) * 8
            case ("eq8" | "eq64" | "ge8") as op, k, x, y:
                lanes = zip(v[x], v[y], strict=True)
                r[k] = sum(1 << i for i, (a, b) in enumerate(lanes)
                           if (a >= b if op == "ge8" else a == b))
            case "mxor", x, k, y:
                v[x] = tuple(a ^ b if (r[k] >> i) & 1 else a
                             for i, (a, b) in enumerate(zip(v[x], v[y], strict=True)))
            case "shr63", x, y:
                v[x] = tuple(a >> 63 for a in v[y])
            case "vand", x, y, z:
                v[x] = tuple(a & b for a, b in zip(v[y], v[z], strict=True))
            case "vor", x, y, z:
                v[x] = tuple(a | b for a, b in zip(v[y], v[z], strict=True))
            case "vxor", x, y, z:
                v[x] = tuple(a ^ b for a, b in zip(v[y], v[z], strict=True))
            case "sub64", x, y, z:
                v[x] = tuple((a - b) & MASK for a, b in zip(v[y], v[z], strict=True))
            case "bnz", x, dest:
                if r[x]:
                    pc = LABELS[dest]
            case "jump", dest:
                pc = LABELS[dest]
            case "out", x:
                assert answer is None and r[x] in (0, 1)
                answer = bool(r[x])
            case "halt",:
                assert answer is not None
                return Trace(answer, hits, None, passing("vf"), passing("vr"))
            case _:
                raise ValueError(ins)
    assert answer is None and pc == LABELS["prefix"]
    result = scalar.execute(PREFIX, data)
    if result.bad:
        raise ValueError("invalid input reached prefix.ram")
    scalar.audit(PREFIX, result, n)
    return Trace(result.decision, hits, result, passing("vf"), passing("vr"))


def path_lengths():
    """Enumerate all loop-cut paths in the assembled program."""
    @cache
    def visit(pc):
        if pc == len(CODE):
            return {("prefix", 0)}
        op, *args = CODE[pc]
        if op == "halt":
            return {("halt", 1)}
        nxt = [pc + 1] if op != "jump" else []
        if op in ("jump", "bnz"):
            nxt.append(LABELS[args[-1]])
        costs = set()
        for i in nxt:
            paths = {(name, 0) for name in ("block", "finish") if LABELS[name] == i}
            for label, cost in paths or visit(i):
                costs.add((label, cost + 1))
        return costs
    return {name: sorted(visit(pc)) for name, pc in
            (("entry", 0), ("block", LABELS["block"]), ("finish", LABELS["finish"]))}
