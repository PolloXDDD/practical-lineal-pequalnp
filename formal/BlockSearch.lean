import Blocks

/-!
# Generating and exploring paired exceptions

This is the unclipped reference reduction. The planner may make any
deterministic choice. A natural fuel permits a fallback to PrefixSAT for
the residual CNF without presupposing any property of the planner.
-/
namespace Blocks
open PrefixSAT

abbrev Pins := List Lit

def eligible (B : Block) (p : Assignment) (t : Bool) : Clause → Bool
  | [] => true
  | l :: c =>
    if B l.1 then
      if setting p t l.1 = l.2 then false else eligible B p t c
    else eligible B p t c

theorem eligibleDark {B : Block} {p : Assignment} {t : Bool} {c : Clause}
    (h : dark B p t c) : eligible B p t c = true := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [eligible]
    by_cases hb : B l.1 = true
    · rw [ite_eq_left hb,ite_eq_right (h _ List.mem_cons_self hb)]
      exact tail
    · rw [ite_eq_right hb]
      exact tail

def winners (B : Block) (guards : Pins) : Clause → List Pins
  | [] => []
  | l :: c =>
    let rest := winners B guards c
    if B l.1 then (l :: guards) :: rest else rest

theorem winnerMem {B : Block} {c : Clause} {l : Lit} (g : Pins)
    (hl : l ∈ c) (h : B l.1 = true) : (l :: g) ∈ winners B g c := by
  induction c with
  | nil => cases hl
  | cons x xs ih =>
    rw [winners]
    rcases mem_head_or_tail hl with e | ht
    · subst x
      rw [ite_eq_left h]
      exact List.mem_cons_self
    · by_cases b : B x.1 = true
      · rw [ite_eq_left b]
        exact List.mem_cons_of_mem _ (ih ht)
      · rw [ite_eq_right b]
        exact ih ht

def candidates (B : Block) (p : Assignment) (t : Bool) : CNF → List Pins
  | [] => []
  | c :: f =>
    (if eligible B p t c then winners B (outside B c) c else []) ++ candidates B p t f

theorem found {f : CNF} {B : Block} {p : Assignment} {t : Bool} {s : Pins}
    (h : Candidate f B p t s) : s ∈ candidates B p t f := by
  obtain ⟨c,hc,hd,l,hl,hb,rfl⟩ := h
  induction f with
  | nil => cases hc
  | cons x xs ih =>
    rw [candidates]
    rcases mem_head_or_tail hc with e | ht
    · subst x
      apply List.mem_append_left
      rw [ite_eq_left (eligibleDark hd)]
      exact winnerMem _ hl hb
    · exact List.mem_append_right _ (ih ht)

/-- Exclude contradictory pins before visiting a branch. -/
def agree (l : Lit) : Pins → Bool
  | [] => true
  | z :: zs =>
    if z.1 = l.1 then if z.2 = l.2 then agree l zs else false else agree l zs

def consistent : Pins → Bool
  | [] => true
  | l :: s => if agree l s then consistent s else false

theorem agreeOfHonors {a : Assignment} {l : Lit} {s : Pins}
    (hl : a l.1 = l.2) (hs : Honors a s) : agree l s = true := by
  induction s with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨hz,ht⟩ := (honorsCons _ _ _).mp hs
    rw [agree]
    by_cases h : z.1 = l.1
    · have same := hz.symm.trans ((congrArg a h).trans hl)
      rw [ite_eq_left h,ite_eq_left same]
      exact ih ht
    · rw [ite_eq_right h]
      exact ih ht

theorem consistentOfHonors {a : Assignment} {s : Pins} (h : Honors a s) :
    consistent s = true := by
  induction s with
  | nil => rfl
  | cons l s ih =>
    obtain ⟨hl,ht⟩ := (honorsCons _ _ _).mp h
    rw [consistent,ite_eq_left (agreeOfHonors hl ht)]
    exact ih ht

theorem joinHonors {a : Assignment} {s t : Pins} (hs : Honors a s) (ht : Honors a t) :
    Honors a (s ++ t) := by
  induction s with
  | nil => exact ht
  | cons l s ih =>
    obtain ⟨hl,tail⟩ := (honorsCons _ _ _).mp hs
    exact (honorsCons _ _ _).mpr ⟨hl,ih tail⟩

def row (s : Pins) : List Pins → List Pins
  | [] => []
  | t :: ts =>
    if consistent (s ++ t) then (s ++ t) :: row s ts else row s ts

def pairs (ts : List Pins) : List Pins → List Pins
  | [] => []
  | s :: ss => row s ts ++ pairs ts ss

theorem rowContains {s t : Pins} {ts : List Pins} (ht : t ∈ ts)
    (ok : consistent (s ++ t) = true) : s ++ t ∈ row s ts := by
  induction ts with
  | nil => cases ht
  | cons z zs ih =>
    rw [row]
    rcases mem_head_or_tail ht with e | h
    · subst z
      rw [ite_eq_left ok]
      exact List.mem_cons_self
    · by_cases hx : consistent (s ++ z) = true
      · rw [ite_eq_left hx]
        exact List.mem_cons_of_mem _ (ih h)
      · rw [ite_eq_right hx]
        exact ih h

theorem pairContains {s t : Pins} {ss ts : List Pins} (hs : s ∈ ss) (ht : t ∈ ts)
    (ok : consistent (s ++ t) = true) : s ++ t ∈ pairs ts ss := by
  induction ss with
  | nil => cases hs
  | cons z zs ih =>
    rw [pairs]
    rcases mem_head_or_tail hs with e | h
    · subst z
      exact List.mem_append_left _ (rowContains ht ok)
    · exact List.mem_append_right _ (ih h)

def exceptions (f : CNF) (B : Block) (p : Assignment) : List Pins :=
  pairs (candidates B p true f) (candidates B p false f)

theorem coversAll (f : CNF) (B : Block) (p : Assignment) : Covers f B p (exceptions f B p) := by
  intro s t hs ht a ha hb
  have ok := joinHonors ha hb
  exact ⟨s ++ t,pairContains (found hs) (found ht) (consistentOfHonors ok),ok⟩

/-- Removing duplicate or subsumed branches preserves the certificate. -/
theorem weaker {f : CNF} {B : Block} {p : Assignment} {qs rs : List Pins}
    (h : Covers f B p qs) (sub : ∀ q ∈ qs, ∃ r ∈ rs, ∀ l ∈ r, l ∈ q) :
    Covers f B p rs := by
  intro s t hs ht a ha hb
  obtain ⟨q,hq,hon⟩ := h s t hs ht a ha hb
  obtain ⟨r,hr,inc⟩ := sub _ hq
  exact ⟨r,hr,fun l hl => hon _ (inc l hl)⟩

def hi (a b : Nat) := if a ≤ b then b else a

theorem hiLeft (a b : Nat) : a ≤ hi a b := by
  unfold hi
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    exact Nat.le_refl _

theorem hiRight (a b : Nat) : b ≤ hi a b := by
  unfold hi
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact Nat.le_refl _
  · rw [ite_eq_right h]
    exact Nat.le_of_lt (Nat.lt_of_not_ge h)

/-- A suffix search bound for arbitrary (possibly sparse) CNF identifiers. -/
def clauseLimit : Clause → Nat
  | [] => 0
  | l :: c => hi (l.1+1) (clauseLimit c)

def bound : CNF → Nat
  | [] => 0
  | c :: f => hi (clauseLimit c) (bound f)

theorem clauseBound {l : Lit} {c : Clause} (h : l ∈ c) : l.1 < clauseLimit c := by
  induction c with
  | nil => cases h
  | cons x xs ih =>
    rcases mem_head_or_tail h with e | ht
    · subst x
      exact hiLeft _ _
    · exact Nat.le_trans (ih ht) (hiRight _ _)

theorem bounded (f : CNF) : InRange (bound f) f := by
  induction f with
  | nil => exact fun _ h => nomatch h
  | cons c f ih =>
    intro d hd l hl
    rcases mem_head_or_tail hd with e | ht
    · subst d
      exact Nat.le_trans (clauseBound hl) (hiLeft _ _)
    · exact Nat.le_trans (ih d ht l hl) (hiRight _ _)

def visit (go : CNF → Bool) (f : CNF) : List Pins → Bool
  | [] => false
  | q :: qs => if go (units f q) then true else visit go f qs

theorem visitSpec {go : CNF → Bool} (ok : ∀ f, go f = true ↔ Satisfiable f)
    (f : CNF) (qs : List Pins) :
    visit go f qs = true ↔ ∃ q ∈ qs, Satisfiable (units f q) := by
  induction qs with
  | nil =>
    constructor
    · exact fun e => Bool.noConfusion e
    · rintro ⟨_,h,_⟩
      cases h
  | cons q qs ih =>
    rw [visit]
    by_cases yes : go (units f q) = true
    · rw [ite_eq_left yes]
      exact ⟨fun _ => ⟨q,List.mem_cons_self,(ok _).mp yes⟩, fun _ => rfl⟩
    · rw [ite_eq_right yes]
      constructor
      · intro h
        obtain ⟨p,hp,hs⟩ := ih.mp h
        exact ⟨p,List.mem_cons_of_mem _ hp,hs⟩
      · rintro ⟨p,hp,hs⟩
        rcases mem_head_or_tail hp with e | ht
        · subst p
          exact (yes ((ok _).mpr hs)).elim
        · exact ih.mpr ⟨p,ht,hs⟩

structure Plan where
  block : Block
  pattern : Assignment
  representative : Nat

def searchBlocks (plan : CNF → Plan) : Nat → CNF → Bool
  | 0, f => (decideCNF f (bound f)).answer
  | k+1, f =>
    let d := plan f
    if d.block d.representative then
      if searchBlocks plan k (collapse d.block d.pattern d.representative f)
      then true
      else visit (searchBlocks plan k) f (exceptions f d.block d.pattern)
    else (decideCNF f (bound f)).answer

theorem correct (plan : CNF → Plan) (k : Nat) (f : CNF) :
    searchBlocks plan k f = true ↔ Satisfiable f := by
  induction k generalizing f with
  | zero => exact decideCNF_correct _ _ (bounded _)
  | succ k ih =>
    rw [searchBlocks]
    by_cases hr : (plan f).block (plan f).representative = true
    · rw [ite_eq_left hr]
      apply Iff.trans _ (split hr (coversAll f _ (plan f).pattern)).symm
      let g := collapse (plan f).block (plan f).pattern (plan f).representative f
      by_cases yes : searchBlocks plan k g = true
      · rw [ite_eq_left yes]
        exact ⟨fun _ => .inl ((ih _).mp yes),fun _ => rfl⟩
      · rw [ite_eq_right yes]
        apply Iff.trans (visitSpec ih _ _)
        exact ⟨fun h => .inr h,fun h => h.resolve_left (fun s => yes ((ih _).mpr s))⟩
    · rw [ite_eq_right hr]
      exact decideCNF_correct _ _ (bounded _)

theorem unsat (plan : CNF → Plan) (k : Nat) (f : CNF) :
    searchBlocks plan k f = false ↔ ¬ Satisfiable f := by
  have good := correct plan k f
  constructor
  · exact fun no h => Bool.noConfusion (no.symm.trans (good.mpr h))
  · intro h
    cases e : searchBlocks plan k f with
    | false => rfl
    | true => exact (h (good.mp e)).elim

end Blocks
#print axioms Blocks.coversAll
#print axioms Blocks.weaker
#print axioms Blocks.correct
#print axioms Blocks.unsat
