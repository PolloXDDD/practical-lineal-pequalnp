import Search

/-!
# Signed block identification with paired exceptions

A setting and its complement share a representative. If neither works in
the outside context of a model, two failed clauses force two compatible
sets of pins. All statements use arbitrary finite CNFs.
-/
namespace Blocks
open PrefixSAT

abbrev Block := Nat → Bool
def setting (p : Assignment) (t : Bool) (i : Nat) : Bool :=
  if t then !(p i) else p i

def replace (B : Block) (p a : Assignment) (t : Bool) : Assignment :=
  fun i => if B i then setting p t i else a i

/-- The collapsed representative is false for p and true for its complement. -/
def rename (B : Block) (p : Assignment) (r : Nat) (l : Lit) : Lit :=
  if B l.1 then (r,!(p l.1 == l.2)) else l

def renameClause (B : Block) (p : Assignment) (r : Nat) : Clause → Clause
  | [] => []
  | l :: c => rename B p r l :: renameClause B p r c

def collapse (B : Block) (p : Assignment) (r : Nat) : CNF → CNF
  | [] => []
  | c :: f => renameClause B p r c :: collapse B p r f

theorem sign (v t w : Bool) :
    t = (!(v == w)) ↔ (if t then !v else v) = w := by
  cases v <;> cases t <;> cases w <;> decide

theorem onLit (B : Block) (p a : Assignment) (r : Nat) (l : Lit) :
    a (rename B p r l).1 = (rename B p r l).2 ↔
    replace B p a (a r) l.1 = l.2 := by
  unfold rename replace
  by_cases h : B l.1 = true
  · rw [ite_eq_left h,ite_eq_left h]
    exact sign _ _ _
  · rw [ite_eq_right h,ite_eq_right h]

theorem onClause (B : Block) (p a : Assignment) (r : Nat) (c : Clause) :
    ClauseHolds a (renameClause B p r c) ↔ ClauseHolds (replace B p a (a r)) c := by
  induction c with
  | nil =>
    constructor <;> rintro ⟨_,h,_⟩ <;> cases h
  | cons l c ih =>
    rw [renameClause]
    exact (clause_iff _ _ _).trans ((or_congr (onLit _ _ _ _ _) ih).trans
      (clause_iff _ _ _).symm)

theorem onFormula (B : Block) (p a : Assignment) (r : Nat) (f : CNF) :
    Models a (collapse B p r f) ↔ Models (replace B p a (a r)) f := by
  induction f with
  | nil =>
    constructor <;> intro _ c h <;> cases h
  | cons c f ih =>
    rw [collapse]
    exact (models_iff _ _ _).trans ((and_congr (onClause _ _ _ _ _) ih).trans
      (models_iff _ _ _).symm)

theorem transfer {f : CNF} {a b : Assignment} (h : Models a f) (e : ∀ i, b i = a i) :
    Models b f := by
  intro c hc
  obtain ⟨l,hl,eq⟩ := h _ hc
  exact ⟨l,hl,(e l.1).trans eq⟩

theorem uniform {B : Block} {p a : Assignment} {r : Nat} {f : CNF} (t : Bool)
    (inside : B r = true) (h : Models (replace B p a t) f) :
    Satisfiable (collapse B p r f) := by
  refine ⟨write a r t,(onFormula _ _ _ _ _).mpr (transfer h ?_)⟩
  intro i
  unfold replace write
  rw [ite_eq_left (Eq.refl r)]
  by_cases eq : i = r
  · subst i
    rw [ite_eq_left inside,ite_eq_left inside]
  · rw [ite_eq_right eq]

/-- A pin set is a conjunction of signed literals. -/
def Honors (a : Assignment) (pins : List Lit) : Prop :=
  ∀ l ∈ pins, a l.1 = l.2

def units (f : CNF) : List Lit → CNF
  | [] => f
  | l :: pins => [l] :: units f pins

theorem honorsCons (a : Assignment) (l : Lit) (pins : List Lit) :
    Honors a (l :: pins) ↔ a l.1 = l.2 ∧ Honors a pins := by
  constructor
  · intro h
    exact ⟨h l List.mem_cons_self, fun z hz => h z (List.mem_cons_of_mem _ hz)⟩
  · rintro ⟨hl,hp⟩ z hz
    rcases mem_head_or_tail hz with e | h
    · subst z
      exact hl
    · exact hp z h

theorem holdsUnit (a : Assignment) (l : Lit) : ClauseHolds a [l] ↔ a l.1 = l.2 := by
  constructor
  · intro h
    rcases (clause_iff _ _ _).mp h with e | ⟨_,h,_⟩
    · exact e
    · cases h
  · exact fun e => ⟨l,List.mem_cons_self,e⟩

theorem unitsSpec (a : Assignment) (f : CNF) (pins : List Lit) :
    Models a (units f pins) ↔ Models a f ∧ Honors a pins := by
  induction pins with
  | nil =>
    exact ⟨fun h => ⟨h,fun _ hm => nomatch hm⟩,fun h => h.1⟩
  | cons l pins ih =>
    rw [units]
    apply Iff.trans (models_iff _ _ _)
    constructor
    · rintro ⟨s,t⟩
      obtain ⟨hf,hp⟩ := ih.mp t
      exact ⟨hf,(honorsCons _ _ _).mpr ⟨(holdsUnit _ _).mp s,hp⟩⟩
    · rintro ⟨hf,h⟩
      obtain ⟨e,hp⟩ := (honorsCons _ _ _).mp h
      exact ⟨(holdsUnit _ _).mpr e,ih.mpr ⟨hf,hp⟩⟩

/-- Outside the block, a clause that fails must have all its literals false. -/
def outside (B : Block) : Clause → List Lit
  | [] => []
  | l :: c => if B l.1 then outside B c else (l.1,!l.2) :: outside B c

def dark (B : Block) (p : Assignment) (t : Bool) (c : Clause) : Prop :=
  ∀ l ∈ c, B l.1 = true → setting p t l.1 ≠ l.2

/-- One literal that held before the replacement, plus all outside pins. -/
def Candidate (f : CNF) (B : Block) (p : Assignment) (t : Bool) (s : List Lit) : Prop :=
  ∃ c ∈ f, dark B p t c ∧ ∃ l ∈ c, B l.1 = true ∧ s = l :: outside B c

theorem complement {v w : Bool} (h : v ≠ w) : v = !w := by
  cases v <;> cases w <;> first | rfl | exact (h rfl).elim

theorem killed {B : Block} {p a : Assignment} {t : Bool} {c : Clause}
    (bad : ¬ ClauseHolds (replace B p a t) c) : Honors a (outside B c) := by
  induction c with
  | nil => exact fun _ h => nomatch h
  | cons l c ih =>
    have tail := ih (fun h => bad ((clause_iff _ _ _).mpr (.inr h)))
    rw [outside]
    by_cases h : B l.1 = true
    · rw [ite_eq_left h]
      exact tail
    · rw [ite_eq_right h]
      refine (honorsCons _ _ _).mpr ⟨complement ?_,tail⟩
      intro e
      apply bad
      refine ⟨l,List.mem_cons_self,?_⟩
      unfold replace
      rw [ite_eq_right h]
      exact e

theorem missed {f : CNF} {B : Block} {p a : Assignment} {t : Bool}
    (old : Models a f) {c : Clause} (hc : c ∈ f)
    (bad : ¬ ClauseHolds (replace B p a t) c) :
    ∃ s, Candidate f B p t s ∧ Honors a s := by
  obtain ⟨l,hl,e⟩ := old c hc
  have forced : B l.1 = true := by
    by_cases h : B l.1 = true
    · exact h
    · apply False.elim
      apply bad
      refine ⟨l,hl,?_⟩
      unfold replace
      rw [ite_eq_right h]
      exact e
  refine ⟨l :: outside B c,⟨c,hc,?_,l,hl,forced,rfl⟩,
    (honorsCons _ _ _).mpr ⟨e,killed bad⟩⟩
  intro z hz hin value
  apply bad
  refine ⟨z,hz,?_⟩
  unfold replace
  rw [ite_eq_left hin]
  exact value

theorem evaluateClause (a : Assignment) (c : Clause) : ClauseHolds a c ∨ ¬ ClauseHolds a c := by
  induction c with
  | nil => exact .inr (fun ⟨_,h,_⟩ => nomatch h)
  | cons l c ih =>
    rcases ih with yes | no
    · exact .inl ((clause_iff _ _ _).mpr (.inr yes))
    · by_cases e : a l.1 = l.2
      · exact .inl ⟨l,List.mem_cons_self,e⟩
      · exact .inr (fun h => ((clause_iff _ _ _).mp h).elim e no)

theorem evaluateFormula (a : Assignment) (f : CNF) :
    Models a f ∨ ∃ c ∈ f, ¬ ClauseHolds a c := by
  induction f with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons c f ih =>
    rcases ih with yes | ⟨d,hd,h⟩
    · rcases evaluateClause a c with y | n
      · exact .inl ((models_iff _ _ _).mpr ⟨y,yes⟩)
      · exact .inr ⟨c,List.mem_cons_self,n⟩
    · exact .inr ⟨d,List.mem_cons_of_mem _ hd,h⟩

/-- The implementation may discard a contradictory pair, combine duplicate
cubes, or keep just a subset of the pins of a stronger cube. -/
def Covers (f : CNF) (B : Block) (p : Assignment) (qs : List (List Lit)) : Prop :=
  ∀ s t, Candidate f B p false s → Candidate f B p true t →
    ∀ a, Honors a s → Honors a t → ∃ q ∈ qs, Honors a q

theorem split {f : CNF} {B : Block} {p : Assignment} {r : Nat} (inside : B r = true)
    {qs : List (List Lit)} (complete : Covers f B p qs) :
    Satisfiable f ↔ Satisfiable (collapse B p r f) ∨ ∃ q ∈ qs, Satisfiable (units f q) := by
  constructor
  · rintro ⟨a,h⟩
    rcases evaluateFormula (replace B p a false) f with success | ⟨c,hc,bad⟩
    · exact .inl (uniform _ inside success)
    rcases evaluateFormula (replace B p a true) f with success | ⟨d,hd,fail⟩
    · exact .inl (uniform _ inside success)
    obtain ⟨s,hs,sa⟩ := missed h hc bad
    obtain ⟨t,ht,ta⟩ := missed h hd fail
    obtain ⟨q,hq,qa⟩ := complete s t hs ht a sa ta
    exact .inr ⟨q,hq,a,(unitsSpec _ _ _).mpr ⟨h,qa⟩⟩
  · rintro (⟨a,h⟩ | ⟨q,_,a,h⟩)
    · exact ⟨replace B p a (a r), (onFormula _ _ _ _ _).mp h⟩
    · exact ⟨a,((unitsSpec _ _ _).mp h).1⟩

end Blocks

#print axioms Blocks.onFormula
#print axioms Blocks.missed
#print axioms Blocks.split
