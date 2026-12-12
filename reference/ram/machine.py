"""Assembler and instrumentation for the subset of formal/Scalar.lean in prefix.ram."""
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from ..dimacs import Formula
from ..prefix import Counts


@dataclass
class Program:
    registers: dict[str, int]
    labels: dict[str, int]
    code: list[tuple[str, int, int, int]]
    source: list[str]


def assemble() -> Program:
    """Resolve labels and register names. The source is fixed independently of n."""
    registers, labels, lines = {"n": 0}, {}, []
    source = Path(__file__).with_name("prefix.ram").read_text(encoding="ascii")
    for raw in source.splitlines():
        line = raw.split("#")[0].strip()
        if not line:
            continue
        if line.endswith(":"):
            if line[:-1] in labels:
                raise ValueError("duplicate label " + line)
            labels[line[:-1]] = len(lines)
        else:
            lines.append(line.split())

    def reg(name):
        if not name.isalnum() or name[0].isdigit():
            raise ValueError("invalid register " + name)
        return registers.setdefault(name, len(registers))

    code = []
    for args in lines:
        match args:
            case ["copy", x, y] if y.isdigit():
                instr = ("imm", reg(x), int(y), 0)
            case ["copy" | "read" | "store" | "load" as op, x, y]:
                instr = (op, reg(x), reg(y), 0)
            case ["eq" | "le" | "lt" | "add" | "sub" | "and" | "shr" | "shl" as op, x, y, z]:
                instr = (op, reg(x), reg(y), reg(z))
            case ["bz" | "bnz" as op, x, label]:
                instr = (op, reg(x), labels[label], 0)
            case ["jump", label]:
                instr = ("jump", labels[label], 0, 0)
            case ["out", x]:
                instr = ("out", reg(x), 0, 0)
            case ["halt"]:
                instr = ("halt", 0, 0, 0)
            case _:
                raise ValueError(f"invalid instruction {args}")
        code.append(instr)
    if not code or any(pc >= len(code) for pc in labels.values()):
        raise ValueError("missing instruction")
    return Program(registers, labels, code, [" ".join(args) for args in lines])


@dataclass
class Run:
    # A set bad register means the program classified the bytes as malformed.
    decision: bool
    bad: bool
    steps: int
    words: int
    counts: Counts
    formula: Formula | None
    hits: list[int]


def width(n: int) -> int:
    return (256 * (n + 2) - 1).bit_length()


def execute(p: Program, data: bytes) -> Run:
    """Execute each instruction. All diagnostics are host-side observations."""
    n = len(data)
    w = width(n)
    mask = (1 << w) - 1
    reg = p.registers
    r = [0] * len(reg)
    r[reg["n"]] = n
    memory = {}  # uninitialized cells are absent
    hits = [0] * len(p.code)
    decision = None
    pc = 0
    while True:
        op, x, y, z = p.code[pc]
        hits[pc] += 1
        pc += 1
        match op:
            case "imm":
                r[x] = y & mask
            case "copy":
                r[x] = r[y]
            case "read":
                r[x] = data[r[y]]
            case "load":
                r[x] = memory[r[y]]
            case "store":
                memory[r[x]] = r[y]
            case "eq":
                r[x] = int(r[y] == r[z])
            case "le":
                r[x] = int(r[y] <= r[z])
            case "lt":
                r[x] = int(r[y] < r[z])
            case "add":
                r[x] = (r[y] + r[z]) & mask
            case "sub":
                r[x] = (r[y] - r[z]) & mask
            case "and":
                r[x] = r[y] & r[z]
            case "shr" | "shl":
                if r[z] >= w:
                    raise ArithmeticError("illegal shift")
                r[x] = r[y] >> r[z] if op == "shr" else (r[y] << r[z]) & mask
            case "bz" | "bnz":
                if (r[x] == 0) == (op == "bz"):
                    pc = y
            case "jump":
                pc = x
            case "out":
                if decision is not None or r[x] > 1:
                    raise ValueError("invalid output")
                decision = bool(r[x])
            case "halt":
                if decision is None:
                    raise ValueError("missing output")
                break
            case _:
                raise ValueError(op)

    # Recover space and search statistics and the dense formula after halt.
    if max(memory) >= 13 * n + 11:
        raise AssertionError("work address out of range")
    bad = bool(r[reg["bad"]])
    counts = Counts(*(hits[p.labels[name]]
                      for name in ("node", "clause_visit", "literal_visit", "flip")))
    parsed = None
    if not bad:
        clauses = []
        slot = 0
        while slot < r[reg["slot"]]:
            end = memory[slot]
            if not slot < end <= r[reg["slot"]]:
                raise AssertionError("invalid clause boundary")
            words = (memory[i] for i in range(slot + 1, end))
            clauses.append([(t >> 1) if t & 1 else -(t >> 1) for t in words])
            slot = end
        parsed = Formula(r[reg["k"]], clauses)
    return Run(decision, bad, sum(hits), len(memory), counts, parsed, hits)


# Lowering this feedback set to a static longest-path calculation counts every
# operation, even those not represented by one of the four search events.
HEADS = ("root_init", "lex", "scan_word", "comment", "bound_digit", "count_digit",
         "name_digit", "trie_init", "node", "next_clause", "next_literal", "backtrack")


def path_costs(p: Program) -> dict[str, int]:
    """Max steps until the next selected label, excluding its instruction."""
    starts = {"entry": 0, **{name: p.labels[name] for name in HEADS}}
    cuts = {p.labels[name] for name in HEADS}
    visiting = set()

    @cache
    def longest(pc: int) -> int:
        if pc in visiting:
            raise ValueError("cycle missed by feedback set")
        visiting.add(pc)
        op, x, y, _ = p.code[pc]
        if op == "halt":
            successors = ()
        elif op == "jump":
            successors = (x,)
        elif op in ("bz", "bnz"):
            successors = (pc + 1, y)
        else:
            successors = (pc + 1,)
        cost = 1 + max((longest(i) for i in successors if i not in cuts), default=0)
        visiting.remove(pc)
        return cost

    return {name: longest(pc) for name, pc in starts.items()}


def visit_bounds(n: int, c: Counts) -> dict[str, int]:
    return dict(entry=1, root_init=11, lex=n+1, scan_word=n, comment=n,
                bound_digit=n, count_digit=n, name_digit=n, trie_init=11*n,
                node=c.nodes, next_clause=c.clauses+c.nodes,
                next_literal=c.literals+c.clauses, backtrack=c.nodes)


def step_bound(n: int, c: Counts) -> int:
    """Path-cost dot visit-bound, including output and halt."""
    return 85 + 339 * n + 17 * c.nodes + 22 * c.clauses + 15 * c.literals


def audit(p: Program, r: Run, n: int) -> None:
    bounds = visit_bounds(n, r.counts)
    for name in HEADS:
        if r.hits[p.labels[name]] > bounds[name]:
            raise AssertionError(("too many visits", name, r.hits[p.labels[name]], bounds[name]))
    if r.steps > step_bound(n, r.counts):
        raise AssertionError(("instruction bound failed", n, r))
    if r.words > 13 * n + 11:
        raise AssertionError(("space bound failed", n, r.words))
