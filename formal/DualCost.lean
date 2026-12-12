import Dual

/-!
Path expansion for the first 1,672 addresses of research/dual/listing.txt.
One list entry per executed instruction. Addresses are absolute. If the
pass returns none, its final jump enters the separate complete continuation.
Input is a decoded CNF. Byte lengths include every escape and payload.
-/

namespace DualCost
open PrefixSAT Dual

def result (f : CNF) : Option Bool :=
  if lo f then some true else if hi f then none else some false

theorem sound (f : CNF) :
    (result f = some true → Satisfiable f) ∧ (result f = some false → ¬ Satisfiable f) := by
  unfold result
  by_cases l : lo f = true
  · rw [ite_eq_left l]
    exact ⟨fun _ => (between6 _).1 l,fun h => nomatch h⟩
  · rw [ite_eq_right l]
    by_cases h : hi f = true
    · rw [ite_eq_left h]
      exact ⟨(fun e => nomatch e),fun e => nomatch e⟩
    · rw [ite_eq_right h]
      exact ⟨(fun e => nomatch e),fun _ sat => h ((between6 _).2 sat)⟩

theorem satDirect {f : CNF} (h : ∃ a, Models a f ∧ Uniform6 a) : result f = some true := by
  rw [result,ite_eq_left ((loSpec _).mpr h)]

theorem unsatDirect {f : CNF} (h : ¬ ∃ a, Retains a f) : result f = some false := by
  have n : ¬ hi f = true := fun b => h ((hiSpec _).mp b)
  have m : ¬ lo f = true := fun b => n ((between6 _).2 ((between6 _).1 b))
  rw [result,ite_eq_right m,ite_eq_right n]

theorem pathLength (a b : List Nat) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    rfl
  | cons x a ih =>
    change (a ++ b).length + 1 = a.length + 1 + b.length
    rw [ih,Nat.add_right_comm]

def code (l : Lit) := 2 * (l.1 + 1) + if l.2 then 0 else 1

/-- Digits after the first two base-2^31 digits, when using an escape. -/
def extra (l : Lit) := (Nat.log2 (code l)) / 31 - 1

def wordsLit (l : Lit) : Nat := if code l < 4294967296 then 1 else 3 + extra l

def wordsClause : Clause → Nat
  | [] => 1
  | x :: c => wordsLit x + wordsClause c

def words : CNF → Nat
  | [] => 0
  | c :: f => wordsClause c + words f

def bytes (f : CNF) := 4 * words f

abbrev Path := List Nat
structure Cursor where
  pc : Nat
  clean : Bool

def target (s : Cursor) (x : Nat) := if s.clean then 8 * x else 128 * x
def outside (l : Lit) := if l.2 then 114 else 131
def after (s : Cursor) (l : Lit) : Cursor :=
  if l.1 < 6 then ⟨target s (code l) + 1,s.clean⟩
  else ⟨outside l + 1,false⟩

def chunkTrace : Nat → Path
  | 0 => []
  | n+1 => 142 :: 143 :: 144 :: 145 :: chunkTrace n

def signTrace (l : Lit) : Path := if l.2 then [146,147,114] else [146,131]

def literalTrace (s : Cursor) (l : Lit) : Path :=
  let p := s.pc
  let dispatch := [p,p+1,p+2,p+3,p+4,p+5,p+6]
  if code l < 4294967296 then
    if l.1 < 6 then dispatch ++ [target s (code l)]
    else [p,p+1,p+2,p+3,p+4,112,113,outside l]
  else dispatch ++ [target s 1,139,140,141] ++ chunkTrace (1 + extra l) ++ signTrace l

def delimiter (s : Cursor) (last : Bool) : Path :=
  let p := s.pc
  if s.clean then [p,p+1,p+2,148,149,150,151,152]
  else if last then [p,p+1,p+2,122,123,124,125,126] else [p,p+1,p+2,122,123,124,125]

def clauseTrace : Clause → Cursor → Bool → Path
  | [], s, last => delimiter s last
  | l :: c, s, last => literalTrace s l ++ clauseTrace c (after s l) last

def stream : CNF → Path
  | [] => []
  | c :: f => clauseTrace c ⟨9,true⟩ f.isEmpty ++ stream f

def finish : Option Bool → Path
  | some true => [153,5,6]
  | some false => [153,154,129,130]
  | none => [153,154,155]

def trace (f : CNF) : Path :=
  [0,1,2,3,4] ++ (if f.isEmpty then [5,6] else stream f ++ finish (result f))

theorem chunkLength (k : Nat) : (chunkTrace k).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (chunkTrace k).length + 4 = _
    rw [ih,Nat.mul_succ]

theorem signBound (l : Lit) : (signTrace l).length ≤ 3 := by
  unfold signTrace
  cases l.2 <;> decide

theorem longBound (k : Nat) : 7 + 4 + 4 * (1 + k) + 3 ≤ 8 * (3 + k) := by
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,Nat.add_right_comm]
  exact Nat.add_le_add (by decide : 18 ≤ 24) (Nat.mul_le_mul_right k (by decide : 4 ≤ 8))

theorem literalBound (s : Cursor) (l : Lit) :
    (literalTrace s l).length ≤ 8 * wordsLit l := by
  unfold wordsLit literalTrace
  dsimp only
  by_cases compact : code l < 4294967296
  · rw [ite_eq_left compact,ite_eq_left compact]
    by_cases core : l.1 < 6
    · rw [ite_eq_left core]
      exact Nat.le_refl 8
    · rw [ite_eq_right core]
      exact Nat.le_refl 8
  · rw [ite_eq_right compact,ite_eq_right compact,pathLength,pathLength,pathLength,chunkLength]
    exact Nat.le_trans (Nat.add_le_add_left (signBound l) (7 + 4 + 4 * (1 + extra l)))
      (longBound (extra l))

theorem delimiterBound (s : Cursor) (last : Bool) : (delimiter s last).length ≤ 8 := by
  unfold delimiter
  cases s.clean <;> cases last <;> first
    | exact Nat.le_refl 8
    | exact (by decide : 7 ≤ 8)

theorem clauseBound (s : Cursor) (c : Clause) (last : Bool) :
    (clauseTrace c s last).length ≤ 8 * wordsClause c := by
  induction c generalizing s with
  | nil => exact delimiterBound _ _
  | cons x c ih =>
    rw [clauseTrace,pathLength,wordsClause,Nat.mul_add]
    exact Nat.add_le_add (literalBound _ _) (ih _)

theorem streamBound (f : CNF) : (stream f).length ≤ 8 * words f := by
  induction f with
  | nil => exact Nat.le_refl 0
  | cons c f ih =>
    rw [stream,pathLength,words,Nat.mul_add]
    exact Nat.add_le_add (clauseBound _ _ _) ih

theorem exitBound (r : Option Bool) : (finish r).length ≤ 4 := by
  cases r with
  | none => decide
  | some b => cases b <;> decide

theorem twiceBytes (n : Nat) : 2 * (4 * n) = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ 4,Nat.mul_add,ih,Nat.mul_succ 8]

theorem budget (f : CNF) : (trace f).length ≤ 2 * bytes f + 9 := by
  rw [trace,pathLength,bytes,twiceBytes]
  by_cases empty : f.isEmpty = true
  · rw [ite_eq_left empty]
    exact Nat.le_trans (by decide : 7 ≤ 9) (Nat.le_add_left _ _)
  · rw [ite_eq_right empty,pathLength]
    have h := Nat.add_le_add_left (Nat.add_le_add (streamBound f) (exitBound (result f))) 5
    rw [Nat.add_left_comm 5 (8 * words f) 4] at h
    exact h

def Covered (f : CNF) := (∃ a, Models a f ∧ Uniform6 a) ∨ ¬ ∃ a, Retains a f

theorem sixCovered {f : CNF} (rg : InRange 6 f) : Covered f := by
  by_cases h : hi f = true
  · exact Or.inl ((loSpec _).mp (exactSix rg h))
  · exact Or.inr (fun e => h ((hiSpec _).mpr e))

theorem decisionBudget {f : CNF} (h : Covered f) :
    ((result f = some true ∧ Satisfiable f) ∨ (result f = some false ∧ ¬ Satisfiable f)) ∧
    (trace f).length ≤ 2 * bytes f + 9 := by
  refine ⟨?_,budget f⟩
  rcases h with y | n
  · exact Or.inl ⟨satDirect y,(sound f).1 (satDirect y)⟩
  · exact Or.inr ⟨unsatDirect n,(sound f).2 (unsatDirect n)⟩

end DualCost
#print axioms DualCost.decisionBudget
#print axioms DualCost.sixCovered
