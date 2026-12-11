import Counts

/-! A family attaining the full binary tree on this solver. -/
namespace PrefixSAT
open Status

/-- No prefix shorter than k determines a scan result. -/
def Delayed (f : CNF) (k : Nat) : Prop :=
  ∀ d, d < k → ∀ a, (scan d a f).status = undecided

structure FullCount (rem : Nat) (s : Outcome) : Prop where
  unsat : s.answer = false
  nodes : s.nodes + 1 = 2^(rem+1)
  flips : s.flips + 1 = 2^rem

theorem merge_full {r : Nat} (s : Scan) {l : Outcome} {t : Unit → Outcome}
    (hl : FullCount r l) (ht : FullCount r (t ())) : FullCount (r+1) (merge s l t) := by
  unfold merge
  rw [ite_eq_right (show l.answer ≠ true from fun h => Bool.noConfusion (hl.unsat.symm.trans h))]
  refine ⟨ht.unsat, ?_, ?_⟩
  · change 1 + l.nodes + (t ()).nodes + 1 = 2^(r+1+1)
    rw [add_nodes, hl.nodes, ht.nodes, Nat.pow_succ 2 (r+1), Nat.mul_two]
  · change l.flips + (t ()).flips + 1 + 1 = 2^(r+1)
    rw [Nat.add_right_comm _ (t ()).flips 1, Nat.add_assoc (l.flips + 1),
      hl.flips, ht.flips, Nat.pow_succ, Nat.mul_two]

theorem full_search {f : CNF} {k : Nat} (hn : ¬ Satisfiable f) (hd : Delayed f k)
    (rem d : Nat) (a : Assignment) (he : d + rem = k) : FullCount rem (search f rem d a) := by
  induction rem generalizing d a with
  | zero =>
    have h : (scan d a f).status ≠ yes := by
      intro hs
      obtain ⟨b, _, hb⟩ := scan_yes hs
      exact hn ⟨b,hb⟩
    rw [search]
    exact ⟨decide_eq_false h,rfl,rfl⟩
  | succ r ih =>
    have lt : d < k := he ▸ Nat.succ_le_succ (Nat.le_add_right d r)
    have he' : d + 1 + r = k := by rw [Nat.succ_add]; exact he
    rw [search, hd d lt a]
    exact merge_full _ (ih _ _ he') (ih _ _ he')

theorem full_tree {f : CNF} {k : Nat} (hn : ¬ Satisfiable f) (hd : Delayed f k) :
    FullCount k (decideCNF f k) :=
  full_search hn hd k 0 _ (Nat.zero_add _)

def positives : Nat → Clause
  | 0 => []
  | n+1 => positives n ++ [(n,true)]

/-- The parameter is the last index. There are n + 1 distinct variables. -/
def hard (n : Nat) : CNF :=
  [positives (n+1), [(n,true)], [(n,false)]]

theorem mem_one {α : Type} {x z : α} (h : z ∈ [x]) : z = x := by
  rcases mem_head_or_tail h with e | he
  · exact e
  · cases he

theorem mem_snoc {α : Type} {x z : α} {xs : List α} (h : z ∈ xs ++ [x]) :
    z ∈ xs ∨ z = x := by
  induction xs with
  | nil => exact .inr (mem_one h)
  | cons y ys ih =>
    rcases mem_head_or_tail h with e | he
    · subst z
      exact .inl List.mem_cons_self
    · rcases ih he with hz | hz
      · exact .inl (List.mem_cons_of_mem y hz)
      · exact .inr hz

theorem positives_range (n : Nat) (l : Lit) (h : l ∈ positives n) : l.1 < n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rcases mem_snoc h with ht | e
    · exact Nat.lt_succ_of_lt (ih ht)
    · subst l
      exact Nat.lt_succ_self _

theorem hard_range (n : Nat) : InRange (n+1) (hard n) := by
  intro c hc l hl
  rcases mem_head_or_tail hc with ec | ht
  · subst c
    exact positives_range _ _ hl
  · rcases mem_head_or_tail ht with e | h
    · subst c
      rw [mem_one hl]
      exact Nat.lt_succ_self _
    · have e := mem_one h
      subst c
      rw [mem_one hl]
      exact Nat.lt_succ_self _

theorem unit_holds {a : Assignment} {l : Lit} (h : ClauseHolds a [l]) : a l.1 = l.2 := by
  obtain ⟨z,hz,he⟩ := h
  rw [← mem_one hz]
  exact he

theorem hard_unsat (n : Nat) : ¬ Satisfiable (hard n) := by
  rintro ⟨a,h⟩
  have tail := ((models_iff _ _ _).mp h).2
  have ht : a n = true := unit_holds ((models_iff _ _ _).mp tail).1
  have hf : a n = false := unit_holds ((models_iff _ _ _).mp
    ((models_iff _ _ _).mp tail).2).1
  exact Bool.noConfusion (ht.symm.trans hf)

theorem not_false_with_unknown {d : Nat} {l : Lit} (a : Assignment)
    (hc : d ≤ l.1) {c : Clause} (hl : l ∈ c) : (scanClause d a c).status ≠ no := by
  induction c with
  | nil => cases hl
  | cons x xs ih =>
    rw [scanClause_cons]
    rcases mem_head_or_tail hl with e | h
    · subst x
      rw [literal, ite_eq_right (Nat.not_lt_of_le hc)]
      cases (scanClause d a xs).status <;> exact fun he => Status.noConfusion he
    · cases literal d a x with
      | yes => exact fun he => Status.noConfusion he
      | no => exact ih h
      | undecided =>
        cases (scanClause d a xs).status <;> exact fun he => Status.noConfusion he

theorem scan_unit_unknown {d n : Nat} (a : Assignment) (v : Bool) (h : d ≤ n) :
    (scanClause d a [(n,v)]).status = undecided := by
  rw [scanClause_cons,literal,ite_eq_right (Nat.not_lt_of_le h)]
  rfl

theorem hard_delayed (n : Nat) : Delayed (hard n) (n+1) := by
  intro d h a
  have hd := Nat.le_of_lt_succ h
  have hm : (n,true) ∈ positives (n+1) :=
    List.mem_append_right _ List.mem_cons_self
  have hn := not_false_with_unknown a hd hm
  unfold hard
  rw [scan_cons,scan_cons,scan_cons,scan_unit_unknown a true hd,scan_unit_unknown a false hd]
  cases e : (scanClause d a (positives (n+1))).status with
  | yes | undecided => rfl
  | no => exact (hn e).elim

theorem hard_full (n : Nat) : FullCount (n+1) (decideCNF (hard n) (n+1)) :=
  full_tree (hard_unsat n) (hard_delayed n)

end PrefixSAT

#print axioms PrefixSAT.hard_range
#print axioms PrefixSAT.hard_unsat
#print axioms PrefixSAT.hard_full
