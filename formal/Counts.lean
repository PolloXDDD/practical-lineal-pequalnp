import Search

/-! Event counts in the reference DFS. No claim of unit-cost Lean arithmetic. -/
namespace PrefixSAT
open Status

def occurrences : CNF → Nat
  | [] => 0
  | c :: f => c.length + occurrences f

theorem scanClause_count (d : Nat) (a : Assignment) (c : Clause) :
    (scanClause d a c).literals ≤ c.length := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons l c ih =>
    rw [scanClause, List.length_cons, Nat.add_comm c.length]
    cases literal d a l with
    | yes => exact Nat.le_add_right 1 _
    | no | undecided => exact Nat.add_le_add_left ih 1

structure ScanBound (f : CNF) (s : Scan) : Prop where
  clauses : s.clauses ≤ f.length
  literals : s.literals ≤ occurrences f

theorem scan_count (d : Nat) (a : Assignment) (f : CNF) : ScanBound f (scan d a f) := by
  induction f with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons c f ih =>
    have hl := scanClause_count d a c
    have hc : 1 + (scan d a f).clauses ≤ (c :: f).length := by
      rw [List.length_cons, Nat.add_comm f.length]
      exact Nat.add_le_add_left ih.clauses 1
    rw [scan]
    dsimp only
    cases (scanClause d a c).status with
    | no =>
      exact ⟨Nat.le_add_left 1 _, Nat.le_trans hl (Nat.le_add_right _ _)⟩
    | yes | undecided =>
      exact ⟨hc, Nat.add_le_add hl ih.literals⟩

structure CountBound (f : CNF) (rem : Nat) (out : Outcome) : Prop where
  nodes : out.nodes + 1 ≤ 2^(rem + 1)
  clauses : out.clauses ≤ out.nodes * f.length
  literals : out.literals ≤ out.nodes * occurrences f
  flips : 2 * out.flips + 1 ≤ out.nodes

theorem terminal_count {s : Scan} {f : CNF} (rem : Nat) (v : Bool) (hs : ScanBound f s) :
    CountBound f rem (terminal s v) := by
  refine ⟨?_,?_,?_,Nat.le_refl _⟩
  · exact Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_add_left 1 rem)
  · change s.clauses ≤ 1 * f.length
    rw [Nat.one_mul]
    exact hs.clauses
  · change s.literals ≤ 1 * occurrences f
    rw [Nat.one_mul]
    exact hs.literals

theorem sum_mul (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem combine_visits {size here left nl : Nat} (hh : here ≤ size) (hl : left ≤ nl * size) :
    here + left ≤ (1 + nl) * size := by
  rw [sum_mul, Nat.one_mul]
  exact Nat.add_le_add hh hl

theorem combine_visits_both {size here left right nl nr : Nat} (hh : here ≤ size)
    (hl : left ≤ nl * size) (hr : right ≤ nr * size) :
    here + left + right ≤ (1 + nl + nr) * size := by
  rw [sum_mul]
  exact Nat.add_le_add (combine_visits hh hl) hr

theorem add_nodes (l r : Nat) : 1 + l + r + 1 = (l+1) + (r+1) := by
  rw [Nat.add_comm 1 l, Nat.add_assoc (l+1) r 1]

theorem add_flips (l r : Nat) : 2 * (l + r + 1) + 1 = 1 + (2*l+1) + (2*r+1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
  change (2*l + 2*r) + (1+1) + 1 = _
  rw [Nat.add_comm 1 (2*l+1), ← Nat.add_assoc _ (2*r) 1,
    Nat.add_assoc (2*l) 1 1, Nat.add_right_comm (2*l) (1+1) (2*r)]

theorem merge_count {s : Scan} {f : CNF} {rem : Nat} {l : Outcome}
    {r : Unit → Outcome} (hs : ScanBound f s) (hl : CountBound f rem l)
    (hr : CountBound f rem (r ())) : CountBound f (rem+1) (merge s l r) := by
  unfold merge
  by_cases e : l.answer = true
  · rw [ite_eq_left e]
    refine ⟨?_,combine_visits hs.clauses hl.clauses,
      combine_visits hs.literals hl.literals, Nat.le_trans hl.flips (Nat.le_add_left _ 1)⟩
    change 1 + l.nodes + 1 ≤ 2 ^ (rem+1+1)
    rw [Nat.add_assoc, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add (Nat.pow_pos (by decide : 0 < 2)) hl.nodes
  · rw [ite_eq_right e]
    refine ⟨?_,combine_visits_both hs.clauses hl.clauses hr.clauses,
      combine_visits_both hs.literals hl.literals hr.literals, ?_⟩
    · change 1 + l.nodes + (r ()).nodes + 1 ≤ 2 ^ (rem+1+1)
      rw [add_nodes, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add hl.nodes hr.nodes
    · change 2*(l.flips + (r ()).flips + 1) + 1 ≤ 1 + l.nodes + (r ()).nodes
      rw [add_flips]
      exact Nat.add_le_add (Nat.add_le_add_left hl.flips 1) hr.flips

theorem search_count (f : CNF) (rem d : Nat) (a : Assignment) :
    CountBound f rem (search f rem d a) := by
  induction rem generalizing d a with
  | zero => exact terminal_count 0 _ (scan_count d a f)
  | succ rem ih =>
    have hs := scan_count d a f
    rw [search]
    cases (scan d a f).status with
    | yes | no => exact terminal_count (rem+1) _ hs
    | undecided => exact merge_count hs (ih _ _) (ih _ _)

theorem decideCNF_count (f : CNF) (k : Nat) : CountBound f k (decideCNF f k) :=
  search_count f k 0 (fun _ => false)

end PrefixSAT

#print axioms PrefixSAT.decideCNF_count
