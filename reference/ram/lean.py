"""Render a concrete Scalar.Program and check individual traces with Lean."""
import os
from pathlib import Path
import subprocess
import tempfile

from ..check import HERE
from .machine import Program, execute


def instruction(op: str, x: int, y: int, z: int) -> str:
    """Map one assembled tuple to one constructor in formal/Scalar.lean."""
    if op in ("read", "load", "store"):
        return f".{op} {x} {y}"
    if op in ("imm", "copy"):
        arg = "imm" if op == "imm" else "reg"
        return f".alu {x} .copy (.{arg} {y}) (.imm 0)"
    if op in ("add", "sub", "lt", "le", "eq", "shl", "shr", "and"):
        operation = "(.bits (fun a b => a && b))" if op == "and" else "." + op
        return f".alu {x} {operation} (.reg {y}) (.reg {z})"
    if op in ("bz", "bnz"):
        return f".branch {x} {'true' if op == 'bz' else 'false'} (.label {y})"
    if op == "jump":
        return f".jump (.label {x})"
    if op == "out":
        return f".out (.reg {x})"
    if op == "halt":
        return ".halt"
    raise ValueError(op)


def render(p: Program, cases: list[bytes]) -> str:
    """Embed trusted test inputs and expected results as constants."""
    dimensions = f"{len(p.registers)} {len(p.code)}"
    listing = ",\n  ".join(instruction(*op) for op in p.code)
    tests = []
    for data in cases:
        r = execute(p, data)
        tests.append(f"({list(data)}, {r.steps}, {str(r.decision).lower()})")
    samples = ",\n  ".join(tests)
    return f"""import Scalar
set_option maxRecDepth 4096

def listing : Array (Scalar.Instr {dimensions}) := #[
  {listing}]

def program : Scalar.Program {dimensions} where
  lengthReg := {p.registers['n']}
  code i := listing[i.val]'(by exact i.isLt)

def tests : List (List Nat × Nat × Bool) := [
  {samples}]

def main : IO Unit := do
  let mut passed := 0
  for (x, fuel, b) in tests do
    unless Scalar.decideBytes program x fuel == some b do
      throw (IO.userError s!"decision mismatch on input {{x}} with fuel {{fuel}}")
    unless Scalar.decideBytes program x (fuel - 1) == none do
      throw (IO.userError s!"stopped early on input {{x}} with fuel {{fuel}}")
    passed := passed + 1
  IO.println s!"Scalar.decideBytes matched {{passed}} cases at measured fuel and one less"
"""


def check(p: Program, cases: list[bytes]) -> None:
    """Build fresh dependencies in the pinned toolchain, then run the adapter."""
    formal = HERE.parent / "formal"
    dependencies = ("Search", "Byte", "Ram", "Digits", "Sensitive", "Length",
                    "Budget", "Slope", "Scalar")
    with tempfile.TemporaryDirectory() as work:
        env = dict(os.environ, LEAN_PATH=work)
        for name in dependencies:
            subprocess.run(["lean", "-o", str(Path(work) / f"{name}.olean"), f"{name}.lean"],
                           cwd=formal, env=env, check=True, stdout=subprocess.DEVNULL)
        adapter = Path(work) / "TraceScalar.lean"
        adapter.write_text(render(p, cases), encoding="utf-8")
        subprocess.run(["lean", "--run", str(adapter)], cwd=formal, env=env, check=True)
