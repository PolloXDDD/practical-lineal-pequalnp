import Family

/-!
The reference search can also visit the entire tree on satisfiable inputs.
The theorem applies whenever all short scans are undecided and any model
must be the final (all-true) leaf on the searched coordinates.
-/
namespace PrefixSAT
open Status

structure Saturated (rem : Nat) (s : Outcome) : Prop where
  nodes : s.nodes + 1 = 2^(rem+1)
  flips : s.flips + 1 = 2^rem

def ForcesTrue (f : CNF) (k : Nat) : Prop :=
  ∀ a, Models a f → ∀ i, i < k → a i = true

theorem merge_saturated {r : Nat} (s : Scan) {l : Outcome} {t : Unit → Outcome}
    (hl : Saturated r l) (ht : Saturated r (t ())) (hn : l.answer ≠ true) :
    Saturated (r+1) (merge s l t) := by
  unfold merge
  rw [ite_eq_right hn]
  constructor
  · change 1 + l.nodes + (t ()).nodes + 1 = 2^(r+1+1)
    rw [add_nodes, hl.nodes, ht.nodes, Nat.pow_succ 2 (r+1), Nat.mul_two]
  · change l.flips + (t ()).flips + 1 + 1 = 2^(r+1)
    rw [Nat.add_right_comm _ (t ()).flips 1, Nat.add_assoc (l.flips + 1),
      hl.flips, ht.flips, Nat.pow_succ, Nat.mul_two]

theorem saturated_search {f : CNF} {k : Nat} (hr : InRange k f)
    (hd : Delayed f k) (hf : ForcesTrue f k) (rem d : Nat) (a : Assignment)
    (he : d + rem = k) : Saturated rem (search f rem d a) := by
  induction rem generalizing d a with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    have lt : d < k := he ▸ Nat.succ_le_succ (Nat.le_add_right d r)
    have he' : d + 1 + r = k := by rw [Nat.succ_add]; exact he
    have hr' : InRange (d + 1 + r) f := by rw [he']; exact hr
    have hn : (search f r (d+1) (write a d false)).answer ≠ true := by
      intro hy
      obtain ⟨b,hb,hm⟩ := (search_correct _ _ _ _ hr').mp hy
      have fixed := hb d (Nat.lt_succ_self _)
      rw [write, ite_eq_left rfl] at fixed
      exact Bool.noConfusion (fixed.trans (hf b hm d lt))
    rw [search, hd d lt a]
    exact merge_saturated _ (ih _ _ he') (ih _ _ he') hn

/-- Implications from pivot p to indices m-1,...,0, followed by unit p. -/
def guards (p : Nat) : Nat → CNF
  | 0 => [[(p,true)]]
  | m+1 => [(m,true),(p,false)] :: guards p m

/-- The leading clause ensures first-occurrence order 0,...,n. -/
def lastSat (n : Nat) : CNF := positives (n+1) :: guards n n

theorem guards_range (p m : Nat) (h : m ≤ p) : InRange (p+1) (guards p m) := by
  induction m with
  | zero =>
    intro c hc l hl
    have e := mem_one hc
    subst c
    rw [mem_one hl]
    exact Nat.lt_succ_self _
  | succ m ih =>
    intro c hc l hl
    rcases mem_head_or_tail hc with e | ht
    · subst c
      rcases mem_head_or_tail hl with el | ht'
      · subst l
        exact Nat.lt_succ_of_lt h
      · rw [mem_one ht']
        exact Nat.lt_succ_self _
    · exact ih (Nat.le_of_lt h) c ht l hl

theorem lastSat_range (n : Nat) : InRange (n+1) (lastSat n) := by
  intro c hc l hl
  rcases mem_head_or_tail hc with e | ht
  · subst c
    exact positives_range _ _ hl
  · exact guards_range n n (Nat.le_refl n) c ht l hl

theorem guards_model (p m : Nat) : Models (fun _ => true) (guards p m) := by
  induction m with
  | zero =>
    refine (models_iff _ _ _).mpr ⟨⟨(p,true), List.mem_cons_self, rfl⟩, ?_⟩
    intro c hc
    cases hc
  | succ m ih =>
    exact (models_iff _ _ _).mpr ⟨⟨(m,true), List.mem_cons_self, rfl⟩, ih⟩

theorem lastSat_sat (n : Nat) : Satisfiable (lastSat n) := by
  refine ⟨fun _ => true, (models_iff _ _ _).mpr ⟨?_, guards_model n n⟩⟩
  exact ⟨(n,true), List.mem_append_right _ List.mem_cons_self, rfl⟩

theorem guards_force (p m : Nat) {a : Assignment} (h : Models a (guards p m)) :
    a p = true ∧ ∀ i, i < m → a i = true := by
  induction m with
  | zero =>
    exact ⟨unit_holds ((models_iff _ _ _).mp h).1, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ m ih =>
    obtain ⟨hc, ht⟩ := (models_iff _ _ _).mp h
    obtain ⟨hp, hm⟩ := ih ht
    refine ⟨hp, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | lt
    · subst i
      rcases (clause_iff _ _ _).mp hc with e | hf
      · exact e
      · have nope : a p = false := unit_holds hf
        exact Bool.noConfusion (nope.symm.trans hp)
    · exact hm i lt

theorem lastSat_forces (n : Nat) : ForcesTrue (lastSat n) (n+1) := by
  intro a h i hi
  obtain ⟨hp, hm⟩ := guards_force n n ((models_iff _ _ _).mp h).2
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | lt
  · subst i
    exact hp
  · exact hm i lt

theorem guards_delayed {d p : Nat} (hd : d ≤ p) (m : Nat) (a : Assignment) :
    (scan d a (guards p m)).status = undecided := by
  induction m with
  | zero =>
    rw [guards, scan_cons, scan_unit_unknown a true hd]
    rfl
  | succ m ih =>
    have hm : (p,false) ∈ [(m,true),(p,false)] :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have hn := not_false_with_unknown a hd hm
    rw [guards, scan_cons, ih]
    cases e : (scanClause d a [(m,true),(p,false)]).status with
    | yes | undecided => rfl
    | no => exact (hn e).elim

theorem lastSat_delayed (n : Nat) : Delayed (lastSat n) (n+1) := by
  intro d h a
  have hd := Nat.le_of_lt_succ h
  have hm : (n,true) ∈ positives (n+1) := List.mem_append_right _ List.mem_cons_self
  have hn := not_false_with_unknown a hd hm
  rw [lastSat, scan_cons, guards_delayed hd]
  cases e : (scanClause d a (positives (n+1))).status with
  | yes | undecided => rfl
  | no => exact (hn e).elim

theorem lastSat_full (n : Nat) :
    (decideCNF (lastSat n) (n+1)).answer = true ∧
    Saturated (n+1) (decideCNF (lastSat n) (n+1)) :=
  ⟨(decideCNF_correct _ _ (lastSat_range n)).mpr (lastSat_sat n),
    saturated_search (lastSat_range n) (lastSat_delayed n) (lastSat_forces n)
      (n+1) 0 _ (Nat.zero_add _)⟩

end PrefixSAT

#print axioms PrefixSAT.lastSat_range
#print axioms PrefixSAT.lastSat_sat
#print axioms PrefixSAT.lastSat_forces
#print axioms PrefixSAT.lastSat_delayed
#print axioms PrefixSAT.lastSat_full
