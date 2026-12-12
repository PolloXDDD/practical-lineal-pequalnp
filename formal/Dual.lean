import WordBounds

/-!
The two 64-bit registers of the six-name pass. Each row gives one bit
in each register. The clause register and the choice of reading loop
are folded left, so the invariant also covers repeated and mixed names.
Identifiers are zero-based and literal polarity true denotes positive.
-/

namespace Dual
open PrefixSAT
open WordSAT

abbrev Row := Pattern × Bool
def value (r : Row) (i : Nat) : Bool := if i < 5 then slot r.1 i else r.2
def first (a : Assignment) : Row := (start a, a 5)
def Uniform6 (a : Assignment) := ∀ i, 5 ≤ i → a i = a 5
def Small (c : Clause) := ∀ l ∈ c, l.1 < 6
def Retains (a : Assignment) (f : CNF) := ∀ c ∈ f, Small c → ClauseHolds a c

theorem uniform (r : Row) : Uniform6 (value r) := by
  intro i hi
  rw [value,ite_eq_right (Nat.not_lt_of_ge hi)]
  rfl

theorem firstOn (a : Assignment) (i : Nat) (lt : i < 6) : value (first a) i = a i := by
  by_cases h : i < 5
  · rw [value,ite_eq_left h]
    exact firstFive a i h
  · have e := Nat.le_antisymm (Nat.le_of_lt_succ lt) (Nat.le_of_not_lt h)
    rw [e]
    rfl

theorem firstAll {a : Assignment} (u : Uniform6 a) (i : Nat) : value (first a) i = a i := by
  by_cases h : i < 5
  · exact firstOn a i (Nat.lt_succ_of_lt h)
  · have e := Nat.le_of_not_lt h
    exact (uniform (first a) i e).trans (u i e).symm

theorem retFirst {a : Assignment} {f : CNF} (h : Retains a f) : Retains (value (first a)) f := by
  intro c hc sm
  obtain ⟨l,hl,e⟩ := h c hc sm
  exact ⟨l,hl,(firstOn a _ (sm l hl)).trans e⟩

/-- Hit bit and predicate that the active loop is the core loop. -/
abbrev State := Bool × Bool

def readClause (r : Row) : Clause → State → State
  | [], s => s
  | l :: c, s =>
    readClause r c (s.1 || decide (value r l.1 = l.2), s.2 && decide (l.1 < 6))

theorem smallCons (x : Lit) (c : Clause) : Small (x :: c) ↔ x.1 < 6 ∧ Small c := by
  constructor
  · exact fun h => ⟨h _ List.mem_cons_self, fun _ hl => h _ (List.mem_cons_of_mem _ hl)⟩
  · rintro ⟨hx,hc⟩ l hl
    rcases mem_head_or_tail hl with e | ht
    · subst l
      exact hx
    · exact hc _ ht

theorem clauseInvariant (r : Row) (c : Clause) (s : State) :
    ((readClause r c s).1 = true ↔ s.1 = true ∨ ClauseHolds (value r) c) ∧
    ((readClause r c s).2 = true ↔ s.2 = true ∧ Small c) := by
  induction c generalizing s with
  | nil =>
    constructor
    · refine ⟨Or.inl,?_⟩
      rintro (h|⟨l,hl,_⟩)
      · exact h
      · cases hl
    · exact ⟨fun h => ⟨h,fun _ hl => nomatch hl⟩,And.left⟩
  | cons l c ih =>
    rw [readClause]
    have part := ih (s.1 || decide (value r l.1 = l.2), s.2 && decide (l.1 < 6))
    constructor
    · apply part.1.trans
      refine Iff.trans ?_ (or_congr Iff.rfl (clause_iff _ _ _).symm)
      have d : decide (value r l.1 = l.2) = true ↔ value r l.1 = l.2 :=
        ⟨of_decide_eq_true,decide_eq_true⟩
      exact (or_congr ((orTrue _ _).trans (or_congr Iff.rfl d)) Iff.rfl).trans or_assoc
    · apply part.2.trans
      refine Iff.trans ?_ (and_congr Iff.rfl (smallCons _ _).symm)
      have d : decide (l.1 < 6) = true ↔ l.1 < 6 := ⟨of_decide_eq_true,decide_eq_true⟩
      exact (and_congr ((andTrue _ _).trans (and_congr Iff.rfl d)) Iff.rfl).trans and_assoc

/-- A row's lower and upper bits just after processing the delimiter. -/
def step (r : Row) (c : Clause) (s : State) : State :=
  let t := readClause r c (false,true)
  (s.1 && t.1, if t.2 then s.2 && t.1 else s.2)

theorem stepInvariant (r : Row) (c : Clause) (s : State) :
    ((step r c s).1 = true ↔ s.1 = true ∧ ClauseHolds (value r) c) ∧
    ((step r c s).2 = true ↔ s.2 = true ∧ (Small c → ClauseHolds (value r) c)) := by
  have h := clauseInvariant r c (false,true)
  have hit : (readClause r c (false,true)).1 = true ↔ ClauseHolds (value r) c := by
    exact h.1.trans ⟨fun x => x.elim (fun e => Bool.noConfusion e) id,Or.inr⟩
  have sm : (readClause r c (false,true)).2 = true ↔ Small c :=
    h.2.trans ⟨And.right,fun x => ⟨rfl,x⟩⟩
  constructor
  · exact (andTrue _ _).trans (and_congr Iff.rfl hit)
  · unfold step
    dsimp only
    by_cases core : (readClause r c (false,true)).2 = true
    · rw [ite_eq_left core]
      have impl : ClauseHolds (value r) c ↔ (Small c → ClauseHolds (value r) c) :=
        ⟨fun x _ => x,fun x => x (sm.mp core)⟩
      exact (andTrue _ _).trans (and_congr Iff.rfl (hit.trans impl))
    · rw [ite_eq_right core]
      exact ⟨fun hs => ⟨hs,fun hc => (core (sm.mpr hc)).elim⟩,And.left⟩

def run (r : Row) : CNF → State → State
  | [], s => s
  | c :: f, s => run r f (step r c s)

theorem retCons (a : Assignment) (c : Clause) (f : CNF) :
    Retains a (c :: f) ↔ (Small c → ClauseHolds a c) ∧ Retains a f := by
  constructor
  · exact fun h => ⟨h _ List.mem_cons_self,fun _ hx => h _ (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨hc,hf⟩ x hx
    rcases mem_head_or_tail hx with e | ht
    · subst x
      exact hc
    · exact hf _ ht

theorem invariant (r : Row) (f : CNF) (s : State) :
    ((run r f s).1 = true ↔ s.1 = true ∧ Models (value r) f) ∧
    ((run r f s).2 = true ↔ s.2 = true ∧ Retains (value r) f) := by
  induction f generalizing s with
  | nil =>
    exact ⟨⟨fun h => ⟨h,fun _ hx => nomatch hx⟩,And.left⟩,
           ⟨fun h => ⟨h,fun _ hx => nomatch hx⟩,And.left⟩⟩
  | cons c f ih =>
    rw [run]
    have a := ih (step r c s)
    have b := stepInvariant r c s
    constructor
    · refine Iff.trans ?_ (and_congr Iff.rfl (models_iff _ _ _).symm)
      exact a.1.trans ((and_congr b.1 Iff.rfl).trans and_assoc)
    · refine Iff.trans ?_ (and_congr Iff.rfl (retCons _ _ _).symm)
      exact a.2.trans ((and_congr b.2 Iff.rfl).trans and_assoc)

def anyRow (g : Row → Bool) := bitOr (fun b => someBit (fun p => g (p,b)))

theorem anyRowSpec (g : Row → Bool) : anyRow g = true ↔ ∃ r, g r = true := by
  apply Iff.trans (bitOrSpec _)
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨p,hp⟩ := (someBitSpec _).mp hb
    exact ⟨(p,b),hp⟩
  · rintro ⟨⟨p,b⟩,h⟩
    exact ⟨b,(someBitSpec _).mpr ⟨p,h⟩⟩

def lo (f : CNF) := anyRow (fun r => (run r f (true,true)).1)
def hi (f : CNF) := anyRow (fun r => (run r f (true,true)).2)

theorem loSpec (f : CNF) : lo f = true ↔ ∃ a, Models a f ∧ Uniform6 a := by
  apply Iff.trans (anyRowSpec _)
  constructor
  · rintro ⟨r,h⟩
    exact ⟨value r,((invariant r f _).1.mp h).2,uniform r⟩
  · rintro ⟨a,ha,u⟩
    refine ⟨first a,(invariant _ _ _).1.mpr ⟨rfl,?_⟩⟩
    intro c hc
    obtain ⟨l,hl,e⟩ := ha c hc
    exact ⟨l,hl,(firstAll u _).trans e⟩

theorem hiSpec (f : CNF) : hi f = true ↔ ∃ a, Retains a f := by
  apply Iff.trans (anyRowSpec _)
  constructor
  · rintro ⟨r,h⟩
    exact ⟨value r,((invariant r f _).2.mp h).2⟩
  · rintro ⟨a,ha⟩
    exact ⟨first a,(invariant _ _ _).2.mpr ⟨rfl,retFirst ha⟩⟩

theorem between6 (f : CNF) :
    (lo f = true → Satisfiable f) ∧ (Satisfiable f → hi f = true) := by
  constructor
  · intro h
    obtain ⟨a,ha,_⟩ := (loSpec _).mp h
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact (hiSpec _).mpr ⟨a,fun c hc _ => ha c hc⟩

theorem exactSix {f : CNF} (rg : InRange 6 f) : hi f = true → lo f = true := by
  intro h
  obtain ⟨a,ha⟩ := (hiSpec _).mp h
  exact (loSpec _).mpr ⟨_,fun c hc => retFirst ha c hc (rg c hc),uniform _⟩

theorem coversFive (f : CNF) :
    (lower f = true → lo f = true) ∧ (hi f = true → upper f = true) := by
  constructor
  · intro h
    obtain ⟨a,ha,u⟩ := (lowerIff _).mp h
    refine (loSpec _).mpr ⟨a,ha,?_⟩
    intro i le
    exact (u i (Nat.le_trans (by decide : 4 ≤ 5) le)).trans (u 5 (by decide)).symm
  · intro h
    obtain ⟨a,ha⟩ := (hiSpec _).mp h
    apply (upperIff _).mpr
    refine ⟨a,?_⟩
    have sub : ∀ g : CNF, ∀ c ∈ core g, c ∈ g := by
      intro g
      induction g with
      | nil => exact fun _ hx => hx
      | cons x xs ih =>
        intro c hc
        rw [core] at hc
        by_cases h : coreClause x = true
        · rw [ite_eq_left h] at hc
          rcases mem_head_or_tail hc with e | ht
          · subst c
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih _ ht)
        · rw [ite_eq_right h] at hc
          exact List.mem_cons_of_mem _ (ih _ hc)
    intro c hc
    exact ha c (sub _ c hc) (fun l hl => Nat.lt_succ_of_lt (coreSmall _ c hc l hl))

end Dual
#print axioms Dual.invariant
#print axioms Dual.between6
#print axioms Dual.exactSix
#print axioms Dual.coversFive
