import Digits

/-! A direct construction of d² distinct same-length, one-byte changes.
    Satisfiability is decided by the CNF semantics in Search.lean. -/
namespace DigitSAT
open PrefixSAT Ram

/-- Restrict a possible replacement to one byte. -/
def Near (x y : Bytes) (i : Nat) : Prop :=
  y.length = x.length ∧ ∀ j, j ≠ i → byteAt y j = byteAt x j

def Many (x : Bytes) (good : Bytes → Prop) (n : Nat) : Prop :=
  ∃ s : List Nat, s.Nodup ∧ s.length = n ∧
    ∀ i ∈ s, ∃ y, Near x y i ∧ good y

def bump : List Nat → List Nat
  | [] => []
  | j :: js => (j+1) :: bump js

theorem bumpLen (s : List Nat) : (bump s).length = s.length := by
  induction s with
  | nil => rfl
  | cons j js ih => rw [bump, List.length_cons, ih, List.length_cons]

theorem bumped {s : List Nat} {i : Nat} (h : i ∈ bump s) : ∃ j ∈ s, i = j+1 := by
  induction s with
  | nil => cases h
  | cons j js ih =>
    rcases mem_head_or_tail h with e | h'
    · exact ⟨j,List.mem_cons_self,e⟩
    · obtain ⟨k,hk,ek⟩ := ih h'
      exact ⟨k,List.mem_cons_of_mem _ hk,ek⟩

theorem bumpDistinct {s : List Nat} (nd : s.Nodup) : (bump s).Nodup := by
  induction s with
  | nil => exact .nil
  | cons i is ih =>
    cases nd with
    | cons h hd =>
      refine List.Pairwise.cons ?_ (ih hd)
      intro k hk eq
      obtain ⟨j,hj,ej⟩ := bumped hk
      exact h j hj (Nat.succ.inj (eq.trans ej))

theorem manyZero (x : Bytes) (good : Bytes → Prop) : Many x good 0 :=
  ⟨[],.nil, rfl,fun _ h => nomatch h⟩

theorem manyMap {x : Bytes} {f g : Bytes → Prop} {n : Nat}
    (h : Many x f n) (imp : ∀ y, f y → g y) : Many x g n := by
  obtain ⟨s,nd,len,hs⟩ := h
  refine ⟨s,nd,len,?_⟩
  intro i hi
  obtain ⟨y,hy,fy⟩ := hs i hi
  exact ⟨y,hy,imp y fy⟩

theorem shiftPositions {x : Bytes} {good : Bytes → Prop} {n : Nat} (b : Nat)
    (h : Many x (fun y => good (b :: y)) n) :
    ∃ s : List Nat, s.Nodup ∧ s.length = n ∧ (∀ i ∈ s, 0 ≠ i) ∧
      ∀ i ∈ s, ∃ y, Near (b :: x) y i ∧ good y := by
  obtain ⟨s,nd,len,hs⟩ := h
  refine ⟨bump s, bumpDistinct nd, (bumpLen _).trans len, ?_,?_⟩
  · intro i hi
    obtain ⟨j,_,e⟩ := bumped hi
    subst i
    exact fun h => Nat.noConfusion h
  · intro i hi
    obtain ⟨j,hj,e⟩ := bumped hi
    subst i
    obtain ⟨y,⟨hy,diff⟩,gy⟩ := hs j hj
    refine ⟨b :: y, ⟨congrArg Nat.succ hy, ?_⟩,gy⟩
    intro a ha
    cases a with
    | zero => rfl
    | succ a => exact diff a (fun h => ha (congrArg Nat.succ h))

theorem prepend {x : Bytes} {good : Bytes → Prop} {n : Nat} (b : Nat)
    (h : Many x (fun y => good (b :: y)) n) : Many (b :: x) good n := by
  obtain ⟨s,nd,len,_,hs⟩ := shiftPositions b h
  exact ⟨s,nd,len,hs⟩

theorem newPosition {x : Bytes} {good : Bytes → Prop} {n : Nat} (b b' : Nat)
    (h : Many x (fun y => good (b :: y)) n) (ok : good (b' :: x)) :
    Many (b :: x) good (n+1) := by
  obtain ⟨s,nd,len,nz,hs⟩ := shiftPositions b h
  refine ⟨0 :: s, List.Pairwise.cons nz nd, congrArg Nat.succ len,?_⟩
  intro i hi
  rcases mem_head_or_tail hi with e | hi'
  · subst i
    refine ⟨b' :: x, ⟨rfl,?_⟩,ok⟩
    intro j hj
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => rfl
  · exact hs _ hi'

theorem before {x : Bytes} {good : Bytes → Prop} {n : Nat} (p : Bytes)
    (h : Many x (fun y => good (p ++ y)) n) : Many (p ++ x) good n := by
  induction p generalizing good with
  | nil => exact h
  | cons b bs ih =>
    rw [List.cons_append]
    exact prepend b (ih (good := fun y => good (b :: y)) h)

/-- Prepending a literal of d digits adds d possible changes to an
    arbitrary continuation already admitting n possible changes. -/
theorem moreDigits {n : Nat} (d : Nat) (x : Bytes) (good : Bytes → Prop)
    (h : Many x (fun y => good (ascii (copies 1 d) ++ y)) n)
    (ok : ∀ t, narrow d t → value (copies 1 d) < value t → good (ascii t ++ x)) :
    Many (ascii (copies 1 d) ++ x) good (n+d) := by
  induction d generalizing good with
  | zero => exact h
  | succ d ih =>
    rw [copies, ascii, List.cons_append]
    refine newPosition 49 50 (ih (fun y => good (49 :: y)) h ?_) ?_
    · intro t ht hv
      exact ok (1 :: t) (consNarrow (by decide) ht) (largerTail ht hv)
    · exact ok (2 :: copies 1 d) (consNarrow (by decide) (ones d)) (largerHead d)

/-- The new positive clause contains a name larger than the negative one. -/
def Changed (d : Nat) (y : Bytes) : Prop :=
  ∃ xs, y = body (copies 1 d) xs ∧ (∀ t ∈ xs, narrow d t) ∧
    ∃ t ∈ xs, value (copies 1 d) < value t

theorem allOnes {k d : Nat} {t : Name} (h : t ∈ copies (copies 1 d) k) : narrow d t := by
  rw [inCopies h]
  exact ones d

theorem allCons {t : Name} {xs : List Name} {d : Nat} (ht : narrow d t)
    (ha : ∀ z ∈ xs, narrow d z) : ∀ z ∈ t :: xs, narrow d z := by
  intro z hz
  rcases mem_head_or_tail hz with e | h
  · subst z
    exact ht
  · exact ha _ h

theorem manyBody (d k : Nat) :
    Many (body (copies 1 d) (copies (copies 1 d) k)) (Changed d) (k*d) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact manyZero _ _
  | succ k ih =>
    rw [copies, body, Nat.succ_mul]
    apply moreDigits
    · apply prepend
      apply manyMap ih
      rintro y ⟨xs,e,ha,t,ht,hv⟩
      subst y
      exact ⟨copies 1 d :: xs, rfl, allCons (ones d) ha, t, List.mem_cons_of_mem _ ht,hv⟩
    · intro t ht hv
      exact ⟨t :: copies (copies 1 d) k, rfl, allCons ht (fun _ h => allOnes h), t,
        List.mem_cons_self, hv⟩

def sample (d : Nat) := encoded (copies 9 d) (copies 1 d) (copies (copies 1 d) d)

theorem unsatSample {valid sat : Bytes → Prop} (ag : AgreesOnFragment valid sat)
    {d : Nat} (hd : 0 < d) : valid (sample d) ∧ ¬ sat (sample d) := by
  have h := ag (copies 9 d) (copies 1 d) (copies (copies 1 d) d)
    (boundName hd) (nameOk hd (ones d)) (fun _ ht => nameOk hd (allOnes ht))
  exact ⟨h.1, fun hs => conflict _ _ (h.2.mp hs)⟩

theorem satChanges {valid sat : Bytes → Prop} (ag : AgreesOnFragment valid sat)
    {d : Nat} (hd : 0 < d) : Many (sample d) (fun y => valid y ∧ sat y) (d*d) := by
  apply before
  apply manyMap (manyBody d d)
  rintro y ⟨xs,e,ha,t,ht,hv⟩
  subst y
  have h := ag (copies 9 d) (copies 1 d) xs (boundName hd) (nameOk hd (ones d))
    (fun u hu => nameOk hd (ha u hu))
  exact ⟨h.1, h.2.mpr (witness ht hv)⟩

theorem sensitivity {valid sat : Bytes → Prop} (ag : AgreesOnFragment valid sat)
    {d : Nat} (hd : 0 < d) :
    valid (sample d) ∧ ¬ sat (sample d) ∧
      ∃ s : List Nat, s.Nodup ∧ s.length = d*d ∧ ∀ i ∈ s, Flip valid sat (sample d) i := by
  obtain ⟨ok,no⟩ := unsatSample ag hd
  obtain ⟨s,nd,len,hs⟩ := satChanges ag hd
  refine ⟨ok,no,s,nd,len,?_⟩
  intro i hi
  obtain ⟨y,⟨len',diff⟩,vy,sy⟩ := hs i hi
  exact ⟨y,vy,len',diff,⟨fun _ => no,fun _ => sy⟩⟩

end DigitSAT
#print axioms DigitSAT.sensitivity
