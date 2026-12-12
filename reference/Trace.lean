import Search

/-!
Test adapter. Each line is a dense variable count followed by signed decimal
literals and zero delimiters. This reads trusted test fixtures, not DIMACS.
-/
open PrefixSAT

def evaluateLine (line : String) : IO String := do
  let size :: fields := line.trimAscii.toString.splitOn " "
    | throw (IO.userError "missing count")
  let some k := size.toNat? | throw (IO.userError "invalid count")
  let mut f : CNF := []
  let mut c : Clause := []
  for field in fields do
    let some value := field.toInt? | throw (IO.userError "invalid literal")
    if value == 0 then
      f := c.reverse :: f
      c := []
    else
      if value.natAbs > k then throw (IO.userError "out of range")
      c := (value.natAbs - 1, decide (value > 0)) :: c
  if !c.isEmpty then throw (IO.userError "unterminated clause")
  let t := decideCNF f.reverse k
  let answer := if t.answer then "SAT" else "UNSAT"
  return s!"{answer} {t.nodes} {t.clauses} {t.literals} {t.flips}"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (← evaluateLine line)
