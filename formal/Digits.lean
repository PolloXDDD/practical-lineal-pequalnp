import Byte
import Search

/-!
A sublanguage of the DIMACS profile with an asymptotically full set of
sensitive bytes. The only SAT semantics used here are the general CNF
semantics of Search.lean. Numerals are actual strings of decimal digits.
-/
namespace DigitSAT

open PrefixSAT Ram

abbrev Bytes := List Nat
abbrev Name := List Nat

/-- Mathematical value of a decimal numeral, most significant digit first. -/
def value : Name → Nat
  | [] => 0
  | x :: xs => x * 10 ^ xs.length + value xs

def ascii : Name → Bytes
  | [] => []
  | x :: xs => (48+x) :: ascii xs

def numeral (x : Name) : Prop :=
  0 < x.length ∧ ∀ u ∈ x, 0 < u ∧ u ≤ 9

def permitted (v t : Name) : Prop :=
  numeral t ∧ 0 < value t ∧ value t ≤ value v

/-- Header "p cnf V 2\n". -/
def header (v : Name) : Bytes :=
  [112,32,99,110,102,32] ++ (ascii v ++ [32,50,10])

/-- A clause of positive literals, then one negative unit. -/
def body (a : Name) : List Name → Bytes
  | [] => [48,10,45] ++ (ascii a ++ [32,48,10])
  | t :: xs => ascii t ++ (32 :: body a xs)

def encoded (v a : Name) (xs : List Name) : Bytes :=
  header v ++ body a xs

def positives : List Name → Clause
  | [] => []
  | t :: xs => (value t,true) :: positives xs

def formula (a : Name) (xs : List Name) : CNF :=
  [positives xs, [(value a,false)]]

/-- Required only on an explicit fragment. Every correct interpreter of
the repository encoding must agree here, even if it accepts more files. -/
def AgreesOnFragment (valid sat : Bytes → Prop) : Prop :=
  ∀ v a xs, numeral v → permitted v a → (∀ t ∈ xs, permitted v t) →
    valid (encoded v a xs) ∧ (sat (encoded v a xs) ↔ Satisfiable (formula a xs))

/- Elementary list lemmas are proved directly to keep the dependency audit
   free even of propositional extensionality. -/
theorem lenCat (xs ys : Bytes) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.succ_add]

theorem lenAscii (xs : Name) : (ascii xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [ascii, List.length_cons, ih, List.length_cons]

def copies {α : Type} (x : α) : Nat → List α
  | 0 => []
  | d+1 => x :: copies x d

theorem lenCopies {α : Type} (x : α) (k : Nat) : (copies x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies, List.length_cons, ih]

theorem inCopies {α : Type} {x y : α} {k : Nat} (h : y ∈ copies x k) : y = x := by
  induction k with
  | zero => cases h
  | succ k ih =>
    rcases mem_head_or_tail h with e | ht
    · exact e
    · exact ih ht

/-- A name of d digits, all ones or twos. -/
def narrow (d : Nat) (t : Name) : Prop :=
  t.length = d ∧ ∀ u ∈ t, 0 < u ∧ u ≤ 2

theorem consNarrow {d : Nat} {x : Nat} {xs : Name}
    (hx : 0 < x ∧ x ≤ 2) (ht : narrow d xs) : narrow (d+1) (x :: xs) := by
  refine ⟨congrArg Nat.succ ht.1, ?_⟩
  intro y hy
  rcases mem_head_or_tail hy with e | he
  · subst y
    exact hx
  · exact ht.2 _ he

theorem ones (d : Nat) : narrow d (copies 1 d) :=
  ⟨lenCopies _ _,fun _ h => inCopies h ▸ (by decide : 0 < 1 ∧ 1 ≤ 2)⟩

theorem boundName {d : Nat} (hd : 0 < d) : numeral (copies 9 d) := by
  refine ⟨(lenCopies 9 d).symm ▸ hd, ?_⟩
  intro u hu
  rw [inCopies hu]
  exact ⟨by decide,Nat.le_refl _⟩

theorem nameLe {d : Nat} {t : Name} (h : narrow d t) : value t ≤ value (copies 9 d) := by
  induction t generalizing d with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have e := h.1
    subst d
    have ht : narrow xs.length xs :=
      ⟨rfl, fun _ hu => h.2 _ (List.mem_cons_of_mem _ hu)⟩
    have hx := (h.2 x List.mem_cons_self).2
    rw [List.length_cons, copies, value, value, lenCopies]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_trans hx (by decide : 2 ≤ 9))) (ih ht)

theorem nameOk {d : Nat} {t : Name} (hd : 0 < d) (h : narrow d t) :
    permitted (copies 9 d) t := by
  have hpos : 0 < t.length := h.1.symm ▸ hd
  refine ⟨⟨hpos, fun u hu => ⟨(h.2 u hu).1,
    Nat.le_trans (h.2 u hu).2 (by decide : 2 ≤ 9)⟩⟩, ?_, nameLe h⟩
  cases t with
  | nil => exact (Nat.not_lt_zero _ hpos).elim
  | cons x xs =>
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (h.2 _ List.mem_cons_self).1
      (Nat.pow_pos (by decide : 0 < 10))) (Nat.le_add_right _ _)

theorem largerHead (d : Nat) : value (copies 1 (d+1)) < value (2 :: copies 1 d) := by
  rw [copies, value, value]
  exact Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) (Nat.pow_pos (by decide : 0 < 10))) _

theorem largerTail {d : Nat} {t : Name} (ht : narrow d t)
    (h : value (copies 1 d) < value t) : value (copies 1 (d+1)) < value (1 :: t) := by
  rw [copies, value, value, lenCopies, ht.1]
  exact Nat.add_lt_add_left h _

/- Truth on the two-clause fragment. -/
theorem inPositive {l : Lit} {xs : List Name} (h : l ∈ positives xs) :
    ∃ t ∈ xs, l = (value t,true) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases mem_head_or_tail h with e | he
    · exact ⟨x,List.mem_cons_self,e⟩
    · obtain ⟨t,ht,et⟩ := ih he
      exact ⟨t,List.mem_cons_of_mem x ht,et⟩

theorem toPositive {t : Name} {xs : List Name} (h : t ∈ xs) :
    (value t,true) ∈ positives xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases mem_head_or_tail h with e | he
    · subst t
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih he)

theorem negative {a : Name} {b : Assignment} (h : ClauseHolds b [(value a,false)]) :
    b (value a) = false := by
  obtain ⟨l,hl,e⟩ := h
  rcases mem_head_or_tail hl with eq | he
  · subst l
    exact e
  · cases he

theorem conflict (a : Name) (k : Nat) : ¬ Satisfiable (formula a (copies a k)) := by
  rintro ⟨b,h⟩
  have hcl := (models_iff _ _ _).mp h
  have hneg := negative ((models_iff _ _ _).mp hcl.2).1
  obtain ⟨l,hl,et⟩ := hcl.1
  obtain ⟨t,ht,el⟩ := inPositive hl
  rw [inCopies ht] at el
  subst l
  exact Bool.noConfusion (hneg.symm.trans et)

theorem witness {a : Name} {xs : List Name} {t : Name} (ht : t ∈ xs)
    (hv : value a < value t) : Satisfiable (formula a xs) := by
  let b : Assignment := fun i => decide (value a < i)
  refine ⟨b, (models_iff _ _ _).mpr ⟨?_, (models_iff _ _ _).mpr ⟨?_,?_⟩⟩⟩
  · exact ⟨(value t,true), toPositive ht, decide_eq_true hv⟩
  · exact ⟨(value a,false), List.mem_cons_self, decide_eq_false (Nat.lt_irrefl _)⟩
  · intro c hc
    cases hc

end DigitSAT

#print axioms DigitSAT.nameOk
#print axioms DigitSAT.conflict
#print axioms DigitSAT.witness
