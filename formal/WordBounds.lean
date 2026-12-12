import Counts

/-!
# A two-sided decision in a fixed 64-bit truth table

The logical presentation uses zero-based names (name 1 in the byte
stream becomes slot 0). There are 2^5 patterns and two halves, for
64 independent bit positions. This file proves the decisions and the
conditions for avoiding search.
-/
namespace WordSAT
open PrefixSAT

abbrev Pattern := Bool × Bool × Bool × Bool × Bool
def slot (p : Pattern) : Assignment
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2.1
  | _ + 4 => p.2.2.2.2

def start (a : Assignment) : Pattern := (a 0,a 1,a 2,a 3,a 4)
def Uniform (a : Assignment) : Prop := ∀ i, 4 ≤ i → a i = a 4

theorem slotUniform (p : Pattern) : Uniform (slot p) := by
  intro i le
  obtain ⟨j,rfl⟩ := Nat.le.dest le
  rw [Nat.add_comm]
  rfl

theorem firstFive (a : Assignment) (i : Nat) (h : i < 5) : slot (start a) i = a i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ i =>
            exact (Nat.not_lt_of_ge (Nat.le_add_left 5 i) h).elim

theorem fromUniform {a : Assignment} (u : Uniform a) (i : Nat) :
    slot (start a) i = a i := by
  by_cases h : i < 5
  · exact firstFive a i h
  · have le := Nat.le_trans (by decide : 4 ≤ 5) (Nat.le_of_not_lt h)
    exact (slotUniform _ i le).trans (u i le).symm

def coreClause : Clause → Bool
  | [] => true
  | l :: c => if l.1 < 5 then coreClause c else false

def core : CNF → CNF
  | [] => []
  | c :: f => if coreClause c then c :: core f else core f

/-- true in the high half means that any literal outside the first
    five variables counts as a possible hit regardless of sign. -/
def literalBit (p : Pattern) (high : Bool) (l : Lit) : Bool :=
  if l.1 < 5 then decide (slot p l.1 = l.2)
  else if high then true else decide (slot p l.1 = l.2)

def clauseBit (p : Pattern) (high : Bool) : Clause → Bool
  | [] => false
  | l :: c => literalBit p high l || clauseBit p high c

def live (p : Pattern) (high : Bool) : CNF → Bool
  | [] => true
  | c :: f => clauseBit p high c && live p high f

theorem orTrue (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem andTrue (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem lowerLit (p : Pattern) (l : Lit) :
    literalBit p false l = true ↔ slot p l.1 = l.2 := by
  unfold literalBit
  by_cases h : l.1 < 5
  · rw [ite_eq_left h]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  · rw [ite_eq_right h]
    exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem lowerClause (p : Pattern) (c : Clause) :
    clauseBit p false c = true ↔ ClauseHolds (slot p) c := by
  induction c with
  | nil =>
    constructor
    · exact fun e => Bool.noConfusion e
    · rintro ⟨_,h,_⟩
      cases h
  | cons l c ih =>
    rw [clauseBit]
    exact (orTrue _ _).trans ((or_congr (lowerLit _ _) ih).trans (clause_iff _ _ _).symm)

theorem lowerBit (p : Pattern) (f : CNF) :
    live p false f = true ↔ Models (slot p) f := by
  induction f with
  | nil => exact ⟨(fun _ _ h => nomatch h),(fun _ => rfl)⟩
  | cons c f ih =>
    rw [live]
    exact (andTrue _ _).trans ((and_congr (lowerClause _ _) ih).trans (models_iff _ _ _).symm)

theorem upperClause (p : Pattern) (c : Clause) :
    clauseBit p true c = if coreClause c then clauseBit p false c else true := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [clauseBit,clauseBit,coreClause, literalBit, literalBit]
    by_cases sm : l.1 < 5
    · rw [ite_eq_left sm,ite_eq_left sm,ite_eq_left sm,ih]
      cases coreClause c <;> cases decide (slot p l.1 = l.2) <;> rfl
    · rw [ite_eq_right sm,ite_eq_right sm,ite_eq_right sm]
      rfl

theorem upperBit (p : Pattern) (f : CNF) : live p true f = live p false (core f) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    rw [live, upperClause,core,ih]
    cases coreClause c <;> rfl

theorem coreSmall (f : CNF) : InRange 5 (core f) := by
  have hc : ∀ c : Clause, coreClause c = true → ∀ l ∈ c, l.1 < 5 := by
    intro c
    induction c with
    | nil => exact fun _ _ h => nomatch h
    | cons x c ih =>
      intro h l hl
      rw [coreClause] at h
      by_cases good : x.1 < 5
      · rw [ite_eq_left good] at h
        rcases mem_head_or_tail hl with e | ht
        · subst l
          exact good
        · exact ih h l ht
      · rw [ite_eq_right good] at h
        cases h
  induction f with
  | nil => exact fun _ h => nomatch h
  | cons c f ih =>
    rw [core]
    by_cases h : coreClause c = true
    · rw [ite_eq_left h]
      intro x hx
      rcases mem_head_or_tail hx with e | ht
      · subst x
        exact hc c h
      · exact ih _ ht
    · rw [ite_eq_right h]
      exact ih

theorem restrictCore {a : Assignment} {f : CNF} (h : Models a f) : Models a (core f) := by
  induction f with
  | nil => exact h
  | cons c f ih =>
    obtain ⟨hc,hf⟩ := (models_iff _ _ _).mp h
    rw [core]
    by_cases good : coreClause c = true
    · rw [ite_eq_left good]
      exact (models_iff _ _ _).mpr ⟨hc,ih hf⟩
    · rw [ite_eq_right good]
      exact ih hf

theorem firstFiveModel {a : Assignment} {f : CNF} (rg : InRange 5 f) (h : Models a f) :
    Models (slot (start a)) f := by
  intro c hc
  obtain ⟨l,hl,e⟩ := h c hc
  exact ⟨l,hl,(firstFive _ _ (rg c hc l hl)).trans e⟩

/-- A finite truth-mask test. This mathematical function enumerates
    bit positions. It is not a new operation in the machine. -/
def bitOr (g : Bool → Bool) := g false || g true

theorem bitOrSpec (g : Bool → Bool) : bitOr g = true ↔ ∃ v, g v = true := by
  apply Iff.trans (orTrue _ _)
  constructor
  · exact fun h => h.elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  · rintro ⟨v,hv⟩
    cases v with
    | false => exact .inl hv
    | true => exact .inr hv

def someBit (g : Pattern → Bool) :=
  bitOr fun a => bitOr fun b => bitOr fun c => bitOr fun d => bitOr fun e => g (a,b,c,d,e)

theorem someBitSpec (g : Pattern → Bool) : someBit g = true ↔ ∃ p, g p = true := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (bitOrSpec _).mp h
    obtain ⟨b,hb⟩ := (bitOrSpec _).mp ha
    obtain ⟨c,hc⟩ := (bitOrSpec _).mp hb
    obtain ⟨d,hd⟩ := (bitOrSpec _).mp hc
    obtain ⟨e,he⟩ := (bitOrSpec _).mp hd
    exact ⟨(a,b,c,d,e),he⟩
  · rintro ⟨⟨a,b,c,d,e⟩,h⟩
    apply (bitOrSpec _).mpr
    refine ⟨a,(bitOrSpec _).mpr ⟨b,(bitOrSpec _).mpr
      ⟨c,(bitOrSpec _).mpr ⟨d,(bitOrSpec _).mpr ⟨e,h⟩⟩⟩⟩⟩

def lower (f : CNF) := someBit (fun p => live p false f)
def upper (f : CNF) := someBit (fun p => live p true f)

theorem lowerIff (f : CNF) :
    lower f = true ↔ ∃ a, Models a f ∧ Uniform a := by
  apply Iff.trans (someBitSpec _)
  constructor
  · rintro ⟨p,h⟩
    exact ⟨slot p,(lowerBit _ _).mp h,slotUniform p⟩
  · rintro ⟨a,h,u⟩
    refine ⟨start a,(lowerBit _ _).mpr ?_⟩
    intro c hc
    obtain ⟨l,hl,e⟩ := h c hc
    exact ⟨l,hl,(fromUniform u l.1).trans e⟩

theorem upperIff (f : CNF) : upper f = true ↔ Satisfiable (core f) := by
  apply Iff.trans (someBitSpec _)
  constructor
  · rintro ⟨p,h⟩
    rw [upperBit] at h
    exact ⟨slot p,(lowerBit _ _).mp h⟩
  · rintro ⟨a,h⟩
    refine ⟨start a,?_⟩
    rw [upperBit]
    exact (lowerBit _ _).mpr (firstFiveModel (coreSmall f) h)

theorem between (f : CNF) :
    (lower f = true → Satisfiable f) ∧ (Satisfiable f → upper f = true) := by
  constructor
  · intro h
    obtain ⟨a,ha,_⟩ := (lowerIff f).mp h
    exact ⟨a,ha⟩
  · rintro ⟨a,h⟩
    exact (upperIff _).mpr ⟨a,restrictCore h⟩

theorem exactSmall {f : CNF} (rg : InRange 5 f) : lower f = upper f := by
  have yes : upper f = true → lower f = true := by
    intro hu
    have sub : ∀ g : CNF, InRange 5 g → core g = g := by
      have subClause : ∀ c : Clause, (∀ l ∈ c, l.1 < 5) → coreClause c = true := by
        intro c
        induction c with
        | nil => exact fun _ => rfl
        | cons l c ih =>
          intro h
          rw [coreClause,ite_eq_left (h l List.mem_cons_self)]
          exact ih (fun _ hl => h _ (List.mem_cons_of_mem _ hl))
      intro g
      induction g with
      | nil => exact fun _ => rfl
      | cons c g ih =>
        intro h
        rw [core,ite_eq_left (subClause _ (h c List.mem_cons_self)),
          ih (fun _ hc => h _ (List.mem_cons_of_mem _ hc))]
    have sat := (upperIff f).mp hu
    rw [sub f rg] at sat
    obtain ⟨a,h⟩ := sat
    exact (lowerIff _).mpr ⟨_,firstFiveModel rg h,slotUniform _⟩
  cases hl : lower f with
  | true => exact ((between f).2 ((between f).1 hl)).symm
  | false =>
    cases hu : upper f with
    | false => rfl
    | true => exact Bool.noConfusion (hl.symm.trans (yes hu))

end WordSAT
#print axioms WordSAT.lowerIff
#print axioms WordSAT.upperIff
#print axioms WordSAT.between
#print axioms WordSAT.exactSmall
