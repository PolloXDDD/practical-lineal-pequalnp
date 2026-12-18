import Blocks

/-!
# Characterization of all simultaneous repairs at two distinct names

A clean clause cannot mention one name with both signs. Repetition of
the same literal is harmless to these statements.
-/
namespace PairRepair
open PrefixSAT Blocks

def flip (p : Assignment) (i j : Nat) : Assignment :=
  fun v => if v = i ∨ v = j then !(p v) else p v

def Clean (c : Clause) : Prop :=
  ∀ l ∈ c, ∀ m ∈ c, l.1 = m.1 → l.2 = m.2

def Occurs (i : Nat) (c : Clause) : Prop := ∃ l ∈ c, l.1 = i

def Hits (p : Assignment) (i : Nat) (c : Clause) : Prop :=
  ∃ l ∈ c, l.1 = i ∧ p l.1 = l.2

def Away (p : Assignment) (i j : Nat) (c : Clause) : Prop :=
  ∃ l ∈ c, l.1 ≠ i ∧ l.1 ≠ j ∧ p l.1 = l.2

def Single (p : Assignment) (i : Nat) (c : Clause) : Prop :=
  Hits p i c ∧ (∀ l ∈ c, p l.1 = l.2 → l.1 = i)

def Permits (p : Assignment) (i j : Nat) (c : Clause) : Prop :=
  (¬ClauseHolds p c → Occurs i c ∨ Occurs j c) ∧
  (Single p i c → Occurs j c) ∧ (Single p j c → Occurs i c) ∧
  ¬(Hits p i c ∧ Hits p j c ∧ ¬Away p i j c)

theorem hitsDec (p : Assignment) (i : Nat) (c : Clause) :
    Hits p i c ∨ ¬Hits p i c := by
  induction c with
  | nil => exact .inr (fun ⟨_,h,_⟩ => nomatch h)
  | cons l c ih =>
    rcases ih with ⟨m,hm,h⟩ | no
    · exact .inl ⟨m,List.mem_cons_of_mem _ hm,h⟩
    · by_cases ok : l.1 = i ∧ p l.1 = l.2
      · exact .inl ⟨l,List.mem_cons_self,ok⟩
      · right
        rintro ⟨m,hm,hit⟩
        rcases mem_head_or_tail hm with e | h
        · subst m
          exact ok hit
        · exact no ⟨_,h,hit⟩

theorem awayDec (p : Assignment) (i j : Nat) (c : Clause) :
    Away p i j c ∨ ¬Away p i j c := by
  induction c with
  | nil => exact .inr (fun ⟨_,h,_⟩ => nomatch h)
  | cons l c ih =>
    rcases ih with ⟨m,hm,h⟩ | no
    · exact .inl ⟨m,List.mem_cons_of_mem _ hm,h⟩
    · by_cases ok : l.1 ≠ i ∧ l.1 ≠ j ∧ p l.1 = l.2
      · exact .inl ⟨l,List.mem_cons_self,ok⟩
      · right
        rintro ⟨m,hm,hit⟩
        rcases mem_head_or_tail hm with e | h
        · subst m
          exact ok hit
        · exact no ⟨_,h,hit⟩

theorem hitTruth {p : Assignment} {i : Nat} {c : Clause}
    (clean : Clean c) (hit : Hits p i c) {l : Lit} (hl : l ∈ c) (e : l.1 = i) :
    p l.1 = l.2 := by
  obtain ⟨m,hm,em,h⟩ := hit
  have eq := e.trans em.symm
  exact (congrArg p eq).trans (h.trans (clean _ hm _ hl eq.symm))

theorem negNe {a b : Bool} (h : (!a) = b) : a ≠ b := by
  intro e
  cases b <;> cases a <;> cases h <;> cases e

theorem stays {p : Assignment} {i j : Nat} {c : Clause} (h : Away p i j c) :
    ClauseHolds (flip p i j) c := by
  obtain ⟨l,hl,ni,nj,hit⟩ := h
  refine ⟨l,hl,?_⟩
  unfold flip
  rw [ite_eq_right (fun h : l.1 = i ∨ l.1 = j => h.elim ni nj)]
  exact hit

theorem turns {p : Assignment} {i j : Nat} {c : Clause}
    (h : Occurs i c) (no : ¬Hits p i c) :
    ClauseHolds (flip p i j) c := by
  obtain ⟨l,hl,e⟩ := h
  refine ⟨l,hl,?_⟩
  unfold flip
  rw [ite_eq_left (Or.inl e : l.1 = i ∨ l.1 = j)]
  have ne : p l.1 ≠ l.2 := fun hit => no ⟨l,hl,e,hit⟩
  exact (complement (Ne.symm ne)).symm

theorem swap {p : Assignment} {i j : Nat} {c : Clause}
    (h : ClauseHolds (flip p i j) c) : ClauseHolds (flip p j i) c := by
  obtain ⟨l,hl,e⟩ := h
  refine ⟨l,hl,?_⟩
  unfold flip at e ⊢
  by_cases h : l.1 = i ∨ l.1 = j
  · rw [ite_eq_left h] at e
    rw [ite_eq_left h.symm]
    exact e
  · rw [ite_eq_right h] at e
    rw [ite_eq_right (fun z : l.1 = j ∨ l.1 = i => h z.symm)]
    exact e

theorem needsPartner {p : Assignment} {i j : Nat} {c : Clause}
    (clean : Clean c) (ok : ClauseHolds (flip p i j) c) (single : Single p i c) :
    Occurs j c := by
  obtain ⟨l,hl,e⟩ := ok
  unfold flip at e
  by_cases z : l.1 = i ∨ l.1 = j
  · rw [ite_eq_left z] at e
    rcases z with eq | eq
    · exact (negNe e (hitTruth clean single.1 hl eq)).elim
    · exact ⟨l,hl,eq⟩
  · rw [ite_eq_right z] at e
    exact (z (.inl (single.2 _ hl e))).elim

theorem forcedSingle {p : Assignment} {i j : Nat} {c : Clause}
    (no : ¬Away p i j c) (yes : Hits p i c) (miss : ¬Hits p j c) :
    Single p i c := by
  refine ⟨yes,?_⟩
  intro l hl h
  by_cases e : l.1 = i
  · exact e
  · exact (no ⟨l,hl,e,(fun ej => miss ⟨l,hl,ej,h⟩),h⟩).elim

theorem pairIff {p : Assignment} {i j : Nat} {c : Clause}
    (clean : Clean c) :
    ClauseHolds (flip p i j) c ↔ Permits p i j c := by
  constructor
  · intro ok
    refine ⟨?_,needsPartner clean ok,needsPartner clean (swap ok),?_⟩
    · intro bad
      obtain ⟨l,hl,e⟩ := ok
      unfold flip at e
      by_cases z : l.1 = i ∨ l.1 = j
      · exact z.elim (fun h => .inl ⟨l,hl,h⟩) (fun h => .inr ⟨l,hl,h⟩)
      · rw [ite_eq_right z] at e
        exact (bad ⟨l,hl,e⟩).elim
    · rintro ⟨hi,hj,no⟩
      obtain ⟨l,hl,e⟩ := ok
      unfold flip at e
      by_cases z : l.1 = i ∨ l.1 = j
      · rw [ite_eq_left z] at e
        exact negNe e (z.elim (hitTruth clean hi hl) (hitTruth clean hj hl))
      · rw [ite_eq_right z] at e
        exact no ⟨l,hl,(fun h => z (.inl h)),(fun h => z (.inr h)),e⟩
  · rintro ⟨bad,left,right,both⟩
    rcases awayDec p i j c with h | no
    · exact stays h
    rcases hitsDec p i c with hi | ni <;> rcases hitsDec p j c with hj | nj
    · exact (both ⟨hi,hj,no⟩).elim
    · exact swap (turns (left (forcedSingle no hi nj)) nj)
    · have no' : ¬Away p j i c := by
        rintro ⟨l,hl,hj,hi,e⟩
        exact no ⟨l,hl,hi,hj,e⟩
      exact turns (right (forcedSingle no' hj ni)) ni
    · have fails : ¬ClauseHolds p c := by
        rintro ⟨l,hl,e⟩
        exact no ⟨l,hl,(fun h => ni ⟨l,hl,h,e⟩),(fun h => nj ⟨l,hl,h,e⟩),e⟩
      exact (bad fails).elim (fun h => turns h ni) (fun h => swap (turns h nj))

theorem modelIff {p : Assignment} {i j : Nat} {f : CNF}
    (clean : ∀ c ∈ f, Clean c) :
    Models (flip p i j) f ↔ ∀ c ∈ f, Permits p i j c := by
  exact ⟨(fun h c hc => (pairIff (clean c hc)).mp (h c hc)),
    (fun h c hc => (pairIff (clean c hc)).mpr (h c hc))⟩

end PairRepair
#print axioms PairRepair.modelIff
