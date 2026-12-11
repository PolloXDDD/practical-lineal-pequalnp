import Init

/-!
# A reference SAT search

This file covers arbitrary finite propositional CNFs, after naming variables by
natural numbers. It proves the result of a prefix search and counts visits.
Logical counters here are mathematical measurements. They are not machine
instructions, and their computation with Lean's Nat is not charged as constant.
-/

namespace PrefixSAT

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assignment := Nat → Bool

/-- A positive occurrence is (i,true) and a negative occurrence is (i,false). -/
def ClauseHolds (a : Assignment) (c : Clause) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

def Models (a : Assignment) (f : CNF) : Prop :=
  ∀ c ∈ f, ClauseHolds a c

def Satisfiable (f : CNF) : Prop := ∃ a, Models a f

def InRange (k : Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, l.1 < k

/-- Only the first d entries of a have been fixed. -/
def Agrees (d : Nat) (a b : Assignment) : Prop :=
  ∀ i, i < d → a i = b i

def Completable (f : CNF) (d : Nat) (a : Assignment) : Prop :=
  ∃ b, Agrees d a b ∧ Models b f

def write (a : Assignment) (d : Nat) (v : Bool) : Assignment :=
  fun i => if i = d then v else a i

inductive Status where
  | yes
  | no
  | undecided
  deriving Repr, DecidableEq

open Status

def disjoin (s t : Status) : Status :=
  match s with
  | yes => yes
  | no => t
  | undecided =>
    match t with
    | yes => yes
    | no => undecided
    | undecided => undecided

def conjoin (s t : Status) : Status :=
  match s with
  | no => no
  | yes => t
  | undecided =>
    match t with
    | yes => undecided
    | no => no
    | undecided => undecided

/-- Only yes and no make claims about completions. -/
def Interprets : Status → Prop → Prop
  | yes, p => p
  | no, p => ¬p
  | undecided, _ => True

theorem disjoin_correct {s t : Status} {p q : Prop}
    (hs : Interprets s p) (ht : Interprets t q) :
    Interprets (disjoin s t) (p ∨ q) := by
  cases s <;> cases t <;> first
    | exact True.intro
    | exact Or.inl hs
    | exact Or.inr ht
    | exact fun h => Or.elim h hs ht

theorem conjoin_correct {s t : Status} {p q : Prop}
    (hs : Interprets s p) (ht : Interprets t q) :
    Interprets (conjoin s t) (p ∧ q) := by
  cases s <;> cases t <;> first
    | exact True.intro
    | exact And.intro hs ht
    | exact fun h => hs h.1
    | exact fun h => ht h.2

theorem interprets_iff {s : Status} {p q : Prop} (hpq : p ↔ q)
    (hs : Interprets s p) : Interprets s q := by
  cases s with
  | yes => exact hpq.mp hs
  | no => exact fun h => hs (hpq.mpr h)
  | undecided => exact True.intro

def literal (d : Nat) (a : Assignment) (l : Lit) : Status :=
  if l.1 < d then if a l.1 = l.2 then yes else no else undecided

structure Scan where
  status : Status
  clauses : Nat
  literals : Nat
  deriving Repr

/-- The containing CNF scan charges the clause visit. -/
def scanClause (d : Nat) (a : Assignment) : Clause → Scan
  | [] => ⟨no, 0, 0⟩
  | l :: c =>
    match literal d a l with
    | yes => ⟨yes, 0, 1⟩
    | no =>
      let t := scanClause d a c
      ⟨t.status, 0, 1 + t.literals⟩
    | undecided =>
      let t := scanClause d a c
      ⟨disjoin undecided t.status, 0, 1 + t.literals⟩

def scan (d : Nat) (a : Assignment) : CNF → Scan
  | [] => ⟨yes, 0, 0⟩
  | c :: f =>
    let s := scanClause d a c
    match s.status with
    | no => ⟨no, 1, s.literals⟩
    | yes =>
      let t := scan d a f
      ⟨t.status, 1 + t.clauses, s.literals + t.literals⟩
    | undecided =>
      let t := scan d a f
      ⟨conjoin undecided t.status, 1 + t.clauses, s.literals + t.literals⟩

theorem scanClause_cons (d : Nat) (a : Assignment) (l : Lit) (c : Clause) :
    (scanClause d a (l :: c)).status =
    disjoin (literal d a l) (scanClause d a c).status := by
  rw [scanClause]
  cases literal d a l <;> rfl

theorem scan_cons (d : Nat) (a : Assignment) (c : Clause) (f : CNF) :
    (scan d a (c :: f)).status =
    conjoin (scanClause d a c).status (scan d a f).status := by
  rw [scan]
  dsimp only
  cases (scanClause d a c).status <;> rfl

theorem mem_head_or_tail {α : Type} {x z : α} {xs : List α} (h : z ∈ x :: xs) :
    z = x ∨ z ∈ xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem clause_iff (a : Assignment) (l : Lit) (c : Clause) :
    ClauseHolds a (l :: c) ↔ a l.1 = l.2 ∨ ClauseHolds a c := by
  constructor
  · rintro ⟨z, hz, e⟩
    rcases mem_head_or_tail hz with h | h
    · subst z
      exact .inl e
    · exact .inr ⟨z, h, e⟩
  · rintro (e | ⟨z, hz, e⟩)
    · exact ⟨l, List.mem_cons_self, e⟩
    · exact ⟨z, List.mem_cons_of_mem l hz, e⟩

theorem models_iff (a : Assignment) (c : Clause) (f : CNF) :
    Models a (c :: f) ↔ ClauseHolds a c ∧ Models a f := by
  constructor
  · intro h
    exact ⟨h c List.mem_cons_self, fun c' hc' => h c' (List.mem_cons_of_mem c hc')⟩
  · rintro ⟨hc,hf⟩ c' hc'
    rcases mem_head_or_tail hc' with e | h
    · subst c'
      exact hc
    · exact hf c' h

theorem literal_correct {d : Nat} {a b : Assignment} (l : Lit) (h : Agrees d a b) :
    Interprets (literal d a l) (b l.1 = l.2) := by
  unfold literal
  by_cases hd : l.1 < d
  · rw [ite_eq_left hd, ←h _ hd]
    by_cases e : a l.1 = l.2
    · rw [ite_eq_left e]
      exact e
    · rw [ite_eq_right e]
      exact e
  · rw [ite_eq_right hd]
    exact True.intro

theorem scanClause_correct {d : Nat} {a b : Assignment} (c : Clause) (h : Agrees d a b) :
    Interprets (scanClause d a c).status (ClauseHolds b c) := by
  induction c with
  | nil =>
    rintro ⟨_,hm,_⟩
    cases hm
  | cons l c ih =>
    rw [scanClause_cons]
    exact interprets_iff (clause_iff b l c).symm (disjoin_correct (literal_correct l h) ih)

theorem scan_correct {d : Nat} {a b : Assignment} (f : CNF) (h : Agrees d a b) :
    Interprets (scan d a f).status (Models b f) := by
  induction f with
  | nil =>
    intro c hc
    cases hc
  | cons c f ih =>
    rw [scan_cons]
    exact interprets_iff (models_iff b c f).symm (conjoin_correct (scanClause_correct c h) ih)

theorem scanClause_total {d : Nat} (a : Assignment) (c : Clause) (h : ∀ l ∈ c, l.1 < d) :
    (scanClause d a c).status ≠ undecided := by
  induction c with
  | nil => exact fun h => Status.noConfusion h
  | cons l c ih =>
    rw [scanClause_cons, literal, ite_eq_left (h _ List.mem_cons_self)]
    by_cases e : a l.1 = l.2
    · rw [ite_eq_left e]
      exact fun h => Status.noConfusion h
    · rw [ite_eq_right e]
      exact ih (fun l' hl' => h l' (List.mem_cons_of_mem l hl'))

theorem scan_total {d : Nat} (a : Assignment) (f : CNF) (h : InRange d f) :
    (scan d a f).status ≠ undecided := by
  induction f with
  | nil => exact fun h => Status.noConfusion h
  | cons c f ih =>
    rw [scan_cons]
    have hc := scanClause_total a c (h _ List.mem_cons_self)
    cases e : (scanClause d a c).status with
    | no => exact fun h => Status.noConfusion h
    | yes => exact ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))
    | undecided => exact (hc e).elim

theorem scan_yes {d : Nat} {a : Assignment} {f : CNF}
    (h : (scan d a f).status = yes) : Completable f d a := by
  have same : Agrees d a a := fun _ _ => rfl
  have proof := scan_correct f same
  rw [h] at proof
  exact ⟨a, same, proof⟩

theorem scan_no {d : Nat} {a : Assignment} {f : CNF}
    (h : (scan d a f).status = no) : ¬ Completable f d a := by
  rintro ⟨b, hb, hm⟩
  have proof := scan_correct f hb
  rw [h] at proof
  exact proof hm

theorem write_agrees {d : Nat} {a b : Assignment} (v : Bool)
    (h : Agrees d a b) (hv : v = b d) : Agrees (d+1) (write a d v) b := by
  intro i hi
  unfold write
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | lt
  · subst i
    rw [ite_eq_left rfl]
    exact hv
  · rw [ite_eq_right (Nat.ne_of_lt lt)]
    exact h i lt

theorem forget {d : Nat} {a : Assignment} {v : Bool} {f : CNF}
    (h : Completable f (d+1) (write a d v)) : Completable f d a := by
  obtain ⟨b, hb, hm⟩ := h
  refine ⟨b, ?_, hm⟩
  intro i hi
  have e := hb i (Nat.lt_succ_of_lt hi)
  rw [write, ite_eq_right (Nat.ne_of_lt hi)] at e
  exact e

theorem split_variable (f : CNF) (d : Nat) (a : Assignment) :
    Completable f d a ↔
      Completable f (d+1) (write a d false) ∨ Completable f (d+1) (write a d true) := by
  constructor
  · rintro ⟨b, hb, hm⟩
    cases e : b d with
    | false => exact .inl ⟨b,write_agrees _ hb e.symm,hm⟩
    | true => exact .inr ⟨b,write_agrees _ hb e.symm,hm⟩
  · exact fun h => Or.elim h forget forget

structure Outcome where
  answer : Bool
  nodes : Nat
  clauses : Nat
  literals : Nat
  flips : Nat
  deriving Repr

def terminal (s : Scan) (v : Bool) : Outcome :=
  ⟨v, 1, s.clauses, s.literals, 0⟩

def merge (s : Scan) (left : Outcome) (right : Unit → Outcome) : Outcome :=
  if left.answer then
    ⟨true, 1 + left.nodes, s.clauses + left.clauses, s.literals + left.literals, left.flips⟩
  else
    let r := right ()
    ⟨r.answer, 1 + left.nodes + r.nodes, s.clauses + left.clauses + r.clauses,
      s.literals + left.literals + r.literals, left.flips + r.flips + 1⟩

/-- Structural recursion on the number of remaining variables.
The zero-fuel fallback cannot be taken with an undecided scan on in-range input. -/
def search (f : CNF) : Nat → Nat → Assignment → Outcome
  | 0, d, a =>
    let s := scan d a f
    terminal s (decide (s.status = yes))
  | rem+1, d, a =>
    let s := scan d a f
    match s.status with
    | yes => terminal s true
    | no => terminal s false
    | undecided =>
      merge s (search f rem (d+1) (write a d false))
        (fun _ => search f rem (d+1) (write a d true))

theorem merge_answer (s : Scan) (l : Outcome) (r : Unit → Outcome) :
    (merge s l r).answer = true ↔ l.answer = true ∨ (r ()).answer = true := by
  unfold merge
  by_cases h : l.answer = true
  · rw [ite_eq_left h]
    exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => .inr e, fun e => e.resolve_left h⟩

theorem search_correct (f : CNF) (rem d : Nat) (a : Assignment) (h : InRange (d + rem) f) :
    (search f rem d a).answer = true ↔ Completable f d a := by
  induction rem generalizing d a with
  | zero =>
    rw [search]
    dsimp only [terminal]
    apply Iff.trans (Iff.intro of_decide_eq_true decide_eq_true)
    constructor
    · exact scan_yes
    · intro hc
      cases hs : (scan d a f).status with
      | yes => rfl
      | no => exact (scan_no hs hc).elim
      | undecided => exact (scan_total a f h hs).elim
  | succ rem ih =>
    rw [search]
    cases hs : (scan d a f).status with
    | yes => exact ⟨fun _ => scan_yes hs, fun _ => rfl⟩
    | no => exact ⟨fun e => Bool.noConfusion e, fun hc => (scan_no hs hc).elim⟩
    | undecided =>
      have hr : InRange (d+1+rem) f := by rw [Nat.succ_add]; exact h
      apply Iff.trans (merge_answer _ _ _)
      apply Iff.trans _ (split_variable f d a).symm
      exact or_congr (ih _ _ hr) (ih _ _ hr)

def decideCNF (f : CNF) (k : Nat) : Outcome :=
  search f k 0 (fun _ => false)

theorem decideCNF_correct (f : CNF) (k : Nat) (h : InRange k f) :
    (decideCNF f k).answer = true ↔ Satisfiable f := by
  have h' : InRange (0+k) f := by rw [Nat.zero_add]; exact h
  unfold decideCNF
  apply Iff.trans (search_correct _ _ _ _ h')
  constructor
  · rintro ⟨b,_,hm⟩
    exact ⟨b,hm⟩
  · rintro ⟨b,hm⟩
    exact ⟨b,fun i hi => (Nat.not_lt_zero i hi).elim,hm⟩

theorem decideCNF_unsat (f : CNF) (k : Nat) (h : InRange k f) :
    (decideCNF f k).answer = false ↔ ¬ Satisfiable f := by
  have hc := decideCNF_correct f k h
  constructor
  · intro hv hm
    exact Bool.noConfusion (hv.symm.trans (hc.mpr hm))
  · intro hns
    cases hv : (decideCNF f k).answer with
    | false => rfl
    | true => exact (hns (hc.mp hv)).elim

end PrefixSAT

#print axioms PrefixSAT.decideCNF_correct
#print axioms PrefixSAT.decideCNF_unsat
