import BlockSearch

/-!
# Simultaneous signed substitutions

Every altered occurrence contributes at most one repair branch.
The choice of the signed map is unrestricted. Representatives need
not form a retraction. Names are the natural numbers of PrefixSAT.
-/
namespace SignedProjection
open PrefixSAT Blocks

abbrev Map := Nat → Lit

def lift (m : Map) (a : Assignment) : Assignment :=
  fun i => decide (a (m i).1 = (m i).2)

def rename (m : Map) (l : Lit) : Lit :=
  ((m l.1).1, if l.2 then (m l.1).2 else !(m l.1).2)

def imageRow (m : Map) : Clause → Clause
  | [] => []
  | l :: c => rename m l :: imageRow m c

def image (m : Map) : CNF → CNF
  | [] => []
  | c :: f => imageRow m c :: image m f

theorem signEq (u s b : Bool) :
    u = (if b then s else !s) ↔ decide (u = s) = b := by
  cases u <;> cases s <;> cases b <;> decide

theorem rowSpec (m : Map) (a : Assignment) (c : Clause) :
    ClauseHolds a (imageRow m c) ↔ ClauseHolds (lift m a) c := by
  induction c with
  | nil => constructor <;> rintro ⟨_,h,_⟩ <;> cases h
  | cons l c ih =>
    rw [imageRow]
    apply Iff.trans (clause_iff _ _ _)
    apply Iff.trans _ (clause_iff _ _ _).symm
    exact or_congr (signEq _ _ _) ih

theorem imageSpec (m : Map) (a : Assignment) (f : CNF) :
    Models a (image m f) ↔ Models (lift m a) f := by
  induction f with
  | nil => exact ⟨(fun _ _ h => nomatch h),(fun _ _ h => nomatch h)⟩
  | cons c f ih =>
    rw [image]
    apply Iff.trans (models_iff _ _ _)
    apply Iff.trans _ (models_iff _ _ _).symm
    exact and_congr (rowSpec _ _ _) ih

/-- Each row shares the pins that falsify its image. -/
def guards : Clause → Pins
  | [] => []
  | l :: c => (l.1,!l.2) :: guards c

def repairs (m : Map) (g : Pins) : Clause → List Pins
  | [] => []
  | l :: c =>
    if rename m l = l then repairs m g c else (l :: g) :: repairs m g c

def exceptions (m : Map) : CNF → List Pins
  | [] => []
  | c :: f => repairs m (guards (imageRow m c)) c ++ exceptions m f

def incidences : CNF → Nat
  | [] => 0
  | c :: f => c.length + incidences f

theorem repairsBound (m : Map) (g : Pins) (c : Clause) :
    (repairs m g c).length ≤ c.length := by
  induction c with
  | nil => exact Nat.le_refl 0
  | cons l c ih =>
    rw [repairs,List.length_cons]
    by_cases h : rename m l = l
    · rw [ite_eq_left h]
      exact Nat.le.step ih
    · rw [ite_eq_right h,List.length_cons]
      exact Nat.succ_le_succ ih

theorem appendLength (xs ys : List Pins) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih,Nat.succ_add]

theorem linear (m : Map) (f : CNF) :
    (exceptions m f).length ≤ incidences f := by
  induction f with
  | nil => exact Nat.le_refl 0
  | cons c f ih =>
    rw [exceptions,appendLength,incidences]
    exact Nat.add_le_add (repairsBound m _ c) ih

theorem guardsFail {a : Assignment} {c : Clause} (bad : ¬ClauseHolds a c) :
    Honors a (guards c) := by
  induction c with
  | nil => exact fun _ h => nomatch h
  | cons l c ih =>
    rw [guards]
    refine (honorsCons _ _ _).mpr ⟨complement ?_,ih ?_⟩
    · exact fun h => bad ((clause_iff _ _ _).mpr (.inl h))
    · exact fun h => bad ((clause_iff _ _ _).mpr (.inr h))

theorem rowMember (m : Map) {l : Lit} {c : Clause} (h : l ∈ c) :
    rename m l ∈ imageRow m c := by
  induction c with
  | nil => cases h
  | cons x c ih =>
    rw [imageRow]
    rcases mem_head_or_tail h with e | h
    · subst l
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem repairMember {m : Map} {l : Lit} {c : Clause} (g : Pins)
    (h : l ∈ c) (ne : rename m l ≠ l) : l :: g ∈ repairs m g c := by
  induction c with
  | nil => cases h
  | cons x c ih =>
    rw [repairs]
    rcases mem_head_or_tail h with e | h
    · subst x
      rw [ite_eq_right ne]
      exact List.mem_cons_self
    · by_cases same : rename m x = x
      · rw [ite_eq_left same]
        exact ih h
      · rw [ite_eq_right same]
        exact List.mem_cons_of_mem _ (ih h)

theorem repaired {a : Assignment} {m : Map} {f : CNF} (old : Models a f)
    (bad : ¬Models a (image m f)) : ∃ q ∈ exceptions m f, Honors a q := by
  induction f with
  | nil => exact (bad (fun _ h => nomatch h)).elim
  | cons c f ih =>
    obtain ⟨hc,hf⟩ := (models_iff _ _ _).mp old
    rw [image] at bad
    rw [exceptions]
    rcases evaluateClause a (imageRow m c) with ok | fail
    · obtain ⟨q,hq,h⟩ := ih hf (fun h => bad ((models_iff _ _ _).mpr ⟨ok,h⟩))
      exact ⟨q,List.mem_append_right _ hq,h⟩
    · obtain ⟨l,hl,hit⟩ := hc
      have ne : rename m l ≠ l := by
        intro e
        have inRow := rowMember m hl
        rw [e] at inRow
        exact fail ⟨l,inRow,hit⟩
      exact ⟨_,List.mem_append_left _ (repairMember _ hl ne),
        (honorsCons _ _ _).mpr ⟨hit,guardsFail fail⟩⟩

theorem split (m : Map) (f : CNF) :
    Satisfiable f ↔ Satisfiable (image m f) ∨
      ∃ q ∈ exceptions m f, Satisfiable (units f q) := by
  constructor
  · rintro ⟨a,h⟩
    rcases evaluateFormula a (image m f) with ok | ⟨c,hc,bad⟩
    · exact .inl ⟨a,ok⟩
    · obtain ⟨q,hq,hon⟩ := repaired h (fun h => bad (h c hc))
      exact .inr ⟨q,hq,a,(unitsSpec _ _ _).mpr ⟨h,hon⟩⟩
  · rintro (⟨a,h⟩ | ⟨q,_,a,h⟩)
    · exact ⟨_,(imageSpec _ _ _).mp h⟩
    · exact ⟨a,((unitsSpec _ _ _).mp h).1⟩

end SignedProjection
#print axioms SignedProjection.linear
#print axioms SignedProjection.split
