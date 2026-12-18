import Search

/-! An exact criterion for positive groups and forbidden transversals.
All the formulas below are ordinary CNF lists over natural-number names.
The definitions include zero groups, empty groups and arbitrary choices of
which negative clauses to retain. -/
namespace Transversal
open PrefixSAT

abbrev Row := List Nat
abbrev Rows := List Row

def prepend (x : Nat) : Rows → Rows
  | [] => []
  | t :: ts => (x :: t) :: prepend x ts

def cross (ts : Rows) : Row → Rows
  | [] => []
  | x :: xs => prepend x ts ++ cross ts xs

def choices : Rows → Rows
  | [] => [[]]
  | r :: gs => cross (choices gs) r

def disjoint : Rows → Prop
  | [] => True
  | r :: gs => (∀ x ∈ r, ∀ s ∈ gs, x ∉ s) ∧ disjoint gs

def clause (b : Bool) : Row → Clause
  | [] => []
  | x :: xs => (x,b) :: clause b xs

def positive : Rows → CNF
  | [] => []
  | r :: gs => clause true r :: positive gs

def negative (keep : Row → Bool) : Rows → CNF
  | [] => []
  | t :: ts =>
    if keep t then clause false t :: negative keep ts else negative keep ts

def formula (gs : Rows) (keep : Row → Bool) :=
  positive gs ++ negative keep (choices gs)

def chosen : Row → Assignment
  | [] => fun _ => false
  | x :: xs => fun i => if i = x then true else chosen xs i

theorem chosenOn {t : Row} {x : Nat} (h : x ∈ t) : chosen t x = true := by
  induction t with
  | nil => cases h
  | cons y ys ih =>
    change (if x = y then true else chosen ys x) = true
    by_cases e : x = y
    · rw [ite_eq_left e]
    · rw [ite_eq_right e]
      exact ih ((mem_head_or_tail h).resolve_left e)

theorem chosenOff {t : Row} {x : Nat} (h : x ∉ t) : chosen t x = false := by
  induction t with
  | nil => rfl
  | cons y ys ih =>
    have ne : x ≠ y := by
      intro e
      subst x
      exact h List.mem_cons_self
    change (if x = y then true else chosen ys x) = false
    rw [ite_eq_right ne]
    exact ih (fun e => h (List.mem_cons_of_mem _ e))

theorem memBoth {α : Type} {a : α} {xs ys : List α} (h : a ∈ xs ++ ys) :
    a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons x xs ih =>
    rcases mem_head_or_tail h with e | ht
    · subst a
      exact .inl List.mem_cons_self
    · exact (ih ht).elim (fun u => .inl (List.mem_cons_of_mem _ u)) Or.inr

theorem fromPrepend {t : Row} {x : Nat} {ts : Rows} (h : t ∈ prepend x ts) :
    ∃ u ∈ ts, t = x :: u := by
  induction ts with
  | nil => cases h
  | cons r rs ih =>
    rcases mem_head_or_tail h with e | ht
    · exact ⟨r,List.mem_cons_self,e⟩
    · obtain ⟨u,hu,e⟩ := ih ht
      exact ⟨u,List.mem_cons_of_mem _ hu,e⟩

theorem inPrepend {t : Row} {ts : Rows} (x : Nat) (h : t ∈ ts) : x :: t ∈ prepend x ts := by
  induction ts with
  | nil => cases h
  | cons u us ih =>
    rcases mem_head_or_tail h with e | ht
    · subst t
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ht)

theorem fromCross {t : Row} {ts : Rows} {r : Row} (h : t ∈ cross ts r) :
    ∃ x ∈ r, ∃ u ∈ ts, t = x :: u := by
  induction r with
  | nil => cases h
  | cons x xs ih =>
    rw [cross] at h
    rcases memBoth h with here | later
    · exact ⟨x,List.mem_cons_self,fromPrepend here⟩
    · obtain ⟨y,hy,rest⟩ := ih later
      exact ⟨y,List.mem_cons_of_mem _ hy,rest⟩

theorem inCross {x : Nat} {r t : Row} {ts : Rows} (hx : x ∈ r) (ht : t ∈ ts) :
    x :: t ∈ cross ts r := by
  induction r with
  | nil => cases hx
  | cons y ys ih =>
    rw [cross]
    rcases mem_head_or_tail hx with e | h
    · subst x
      exact List.mem_append_left _ (inPrepend _ ht)
    · exact List.mem_append_right _ (ih h)

theorem fromRow {gs : Rows} {t : Row} {i : Nat} (ht : t ∈ choices gs) (hi : i ∈ t) :
    ∃ r ∈ gs, i ∈ r := by
  induction gs generalizing t with
  | nil =>
    rcases mem_head_or_tail ht with e|h
    · subst t
      cases hi
    · cases h
  | cons r gs ih =>
    obtain ⟨x,hx,u,hu,rfl⟩ := fromCross ht
    rcases mem_head_or_tail hi with e|h
    · subst i
      exact ⟨r,List.mem_cons_self,hx⟩
    · obtain ⟨s,hs,p⟩ := ih hu h
      exact ⟨s,List.mem_cons_of_mem _ hs,p⟩

theorem outside {r : Row} {gs : Rows} {x : Nat} {t : Row}
    (dj : disjoint (r :: gs)) (hx : x ∈ r) (ht : t ∈ choices gs) : x ∉ t := by
  intro inT
  obtain ⟨s,hs,h⟩ := fromRow ht inT
  exact dj.1 _ hx _ hs h

/-- No different transversal contains every element of another. -/
theorem separates {gs : Rows} {t u : Row} (dj : disjoint gs)
    (ht : t ∈ choices gs) (hu : u ∈ choices gs) (ne : t ≠ u) :
    ∃ i ∈ t, i ∉ u := by
  induction gs generalizing t u with
  | nil =>
    rcases mem_head_or_tail ht with e|h
    · rcases mem_head_or_tail hu with e'|h'
      · exact (ne (e.trans e'.symm)).elim
      · cases h'
    · cases h
  | cons r gs ih =>
    obtain ⟨x,hx,v,hv,rfl⟩ := fromCross ht
    obtain ⟨y,hy,w,hw,rfl⟩ := fromCross hu
    by_cases xy : x = y
    · subst y
      obtain ⟨i,hi,missing⟩ := ih dj.2 hv hw (fun e => ne (congrArg (List.cons x) e))
      refine ⟨i,List.mem_cons_of_mem _ hi,?_⟩
      intro h
      rcases mem_head_or_tail h with e|tail
      · subst i
        exact outside dj hx hv hi
      · exact missing tail
    · exact ⟨x,List.mem_cons_self,fun h =>
        (mem_head_or_tail h).elim xy (outside dj hx hw)⟩

theorem holds (a : Assignment) (b : Bool) (r : Row) :
    ClauseHolds a (clause b r) ↔ ∃ x ∈ r, a x = b := by
  induction r with
  | nil =>
    constructor <;> rintro ⟨_,h,_⟩ <;> cases h
  | cons x xs ih =>
    apply (clause_iff a (x,b) (clause b xs)).trans
    constructor
    · rintro (e|h)
      · exact ⟨x,List.mem_cons_self,e⟩
      · obtain ⟨y,hy,eq⟩ := ih.mp h
        exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩
    · rintro ⟨y,hy,eq⟩
      rcases mem_head_or_tail hy with e | h
      · subst y
        exact .inl eq
      · exact .inr (ih.mpr ⟨y,h,eq⟩)

theorem pick {a : Assignment} {gs : Rows} (h : Models a (positive gs)) :
    ∃ t ∈ choices gs, ∀ i ∈ t, a i = true := by
  induction gs with
  | nil => exact ⟨[],List.mem_cons_self,fun _ hx => nomatch hx⟩
  | cons r gs ih =>
    obtain ⟨hr,hg⟩ := (models_iff _ _ _).mp h
    obtain ⟨x,hx,ok⟩ := (holds a true r).mp hr
    obtain ⟨t,ht,hit⟩ := ih hg
    refine ⟨x :: t,inCross hx ht,?_⟩
    intro i hi
    rcases mem_head_or_tail hi with e|h'
    · subst i
      exact ok
    · exact hit _ h'

theorem pickBack {a : Assignment} {gs : Rows} {t : Row}
    (ht : t ∈ choices gs) (hit : ∀ i ∈ t, a i = true) : Models a (positive gs) := by
  induction gs generalizing t with
  | nil => exact fun _ h => nomatch h
  | cons r gs ih =>
    obtain ⟨x,hx,u,hu,rfl⟩ := fromCross ht
    exact (models_iff _ _ _).mpr ⟨(holds a true r).mpr ⟨x,hx,hit _ List.mem_cons_self⟩,
      ih hu (fun i hi => hit i (List.mem_cons_of_mem _ hi))⟩

theorem negIff (a : Assignment) (keep : Row → Bool) (ts : Rows) :
    Models a (negative keep ts) ↔ ∀ t ∈ ts, keep t = true → ClauseHolds a (clause false t) := by
  induction ts with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ _ h => nomatch h⟩
  | cons t ts ih =>
    rw [negative]
    by_cases k : keep t = true
    · rw [ite_eq_left k]
      apply (models_iff _ _ _).trans
      constructor
      · rintro ⟨c,g⟩ u hu ok
        rcases mem_head_or_tail hu with e|h
        · subst u
          exact c
        · exact ih.mp g _ h ok
      · exact fun h => ⟨h t List.mem_cons_self k, ih.mpr (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩
    · rw [ite_eq_right k]
      apply ih.trans
      constructor
      · intro h u hu ok
        rcases mem_head_or_tail hu with e|ht
        · subst u
          exact (k ok).elim
        · exact h u ht ok
      · exact fun h u hu => h u (List.mem_cons_of_mem _ hu)

theorem choiceModel {gs : Rows} {t : Row} {keep : Row → Bool} (dj : disjoint gs)
    (ht : t ∈ choices gs) (missing : keep t = false) :
    Models (chosen t) (formula gs keep) := by
  have pos : Models (chosen t) (positive gs) := by
    apply pickBack ht
    intro i h
    exact chosenOn h
  have neg : Models (chosen t) (negative keep (choices gs)) := by
    apply (negIff _ _ _).mpr
    intro u hu k
    have ne : u ≠ t := by
      intro e
      subst u
      rw [missing] at k
      cases k
    obtain ⟨i,hi,hx⟩ := separates dj hu ht ne
    apply (holds _ _ _).mpr
    refine ⟨i,hi,?_⟩
    exact chosenOff hx
  exact fun c hc => (memBoth hc).elim (pos c) (neg c)

/-- Exact projected decision for any subset of excluded tuples. -/
theorem criterion {gs : Rows} (dj : disjoint gs) (keep : Row → Bool) :
    Satisfiable (formula gs keep) ↔ ∃ t ∈ choices gs, keep t = false := by
  constructor
  · rintro ⟨a,m⟩
    have pos : Models a (positive gs) := fun c hc => m c (List.mem_append_left _ hc)
    have neg : Models a (negative keep (choices gs)) := fun c hc => m c (List.mem_append_right _ hc)
    obtain ⟨t,ht,h⟩ := pick pos
    refine ⟨t,ht,?_⟩
    cases k : keep t with
    | false => rfl
    | true =>
      obtain ⟨i,hi,e⟩ := (holds _ _ _).mp ((negIff _ _ _).mp neg _ ht k)
      exact Bool.noConfusion ((h i hi).symm.trans e)
  · rintro ⟨t,ht,missing⟩
    exact ⟨chosen t,choiceModel dj ht missing⟩

def interval : Nat → Nat → Row
  | _, 0 => []
  | b, d+1 => b :: interval (b+1) d

def uniform (d : Nat) : Nat → Nat → Rows
  | _, 0 => []
  | b, g+1 => interval b d :: uniform d (b+d) g

theorem intervalBounds {x b d : Nat} (h : x ∈ interval b d) : b ≤ x ∧ x < b + d := by
  induction d generalizing b with
  | zero => cases h
  | succ d ih =>
    rcases mem_head_or_tail h with e|ht
    · subst x
      exact ⟨Nat.le_refl _, Nat.succ_le_succ (Nat.le_add_right _ _)⟩
    · obtain ⟨lo,hi⟩ := ih ht
      rw [Nat.add_assoc, Nat.add_comm 1] at hi
      exact ⟨Nat.le_of_lt lo, hi⟩

theorem later {x b g d : Nat} {r : Row} (hr : r ∈ uniform d b g) (hx : x ∈ r) : b ≤ x := by
  induction g generalizing b with
  | zero => cases hr
  | succ g ih =>
    rcases mem_head_or_tail hr with e|h
    · subst r
      exact (intervalBounds hx).1
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)

theorem uniformDisjoint (d b g : Nat) : disjoint (uniform d b g) := by
  induction g generalizing b with
  | zero => exact True.intro
  | succ g ih =>
    refine ⟨?_,ih _⟩
    intro x hx s hs h
    exact Nat.not_lt_of_ge (later hs h) (intervalBounds hx).2

def skip : Row → Row → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => true
  | x :: xs, y :: ys => if x = y then skip xs ys else true

theorem skipsOnly (t u : Row) : skip t u = false ↔ t = u := by
  induction t generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases u with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      rw [skip]
      by_cases e : x = y
      · subst y
        rw [ite_eq_left (Eq.refl x)]
        exact ⟨fun h => congrArg (List.cons x) ((ih ys).mp h),
          fun h => (ih ys).mpr (List.cons.inj h).2⟩
      · rw [ite_eq_right e]
        exact ⟨(fun h => nomatch h),fun h => (e (List.cons.inj h).1).elim⟩

def family (g d : Nat) (keep : Row → Bool) := formula (uniform d 0 g) keep

theorem full (g d : Nat) : ¬ Satisfiable (family g d (fun _ => true)) := by
  intro h
  obtain ⟨_,_,f⟩ := (criterion (uniformDisjoint d 0 g) (fun _ => true)).mp h
  cases f

theorem omitted (g d : Nat) {t : Row} (ht : t ∈ choices (uniform d 0 g)) :
    Models (chosen t) (family g d (skip t)) :=
  choiceModel (uniformDisjoint d 0 g) ht ((skipsOnly t t).mpr rfl)


theorem appended {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = xs.length.succ + ys.length
    rw [ih,Nat.succ_add]

theorem prependLength (x : Nat) (ts : Rows) : (prepend x ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg Nat.succ ih

theorem crossLength (ts : Rows) (r : Row) : (cross ts r).length = r.length * ts.length := by
  induction r with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [cross,appended,prependLength,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem intervalLength (b d : Nat) : (interval b d).length = d := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih => exact congrArg Nat.succ (ih _)

theorem count (d b g : Nat) : (choices (uniform d b g)).length = d^g := by
  induction g generalizing b with
  | zero => rfl
  | succ g ih =>
    rw [uniform,choices,crossLength,intervalLength,ih,Nat.mul_comm,Nat.pow_succ]

theorem posLength (d b g : Nat) : (positive (uniform d b g)).length = g := by
  induction g generalizing b with
  | zero => rfl
  | succ g ih => exact congrArg Nat.succ (ih _)

theorem negLength (ts : Rows) : (negative (fun _ => true) ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg Nat.succ ih

theorem clauseCount (g d : Nat) :
    (family g d (fun _ => true)).length = g + d^g := by
  rw [family,formula,appended,posLength,negLength,count]

def distinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ distinct xs

theorem intervalDistinct (b d : Nat) : distinct (interval b d) := by
  induction d generalizing b with
  | zero => exact True.intro
  | succ d ih =>
    refine ⟨?_,ih _⟩
    intro h
    exact Nat.lt_irrefl b (intervalBounds h).1

theorem prependDistinct (x : Nat) {ts : Rows} (h : distinct ts) : distinct (prepend x ts) := by
  induction ts with
  | nil => exact True.intro
  | cons t ts ih =>
    refine ⟨?_,ih h.2⟩
    intro bad
    obtain ⟨u,hu,e⟩ := fromPrepend bad
    exact h.1 ((List.cons.inj e).2.symm ▸ hu)

theorem appendDistinct {ts us : Rows} (ht : distinct ts) (hu : distinct us)
    (dj : ∀ t ∈ ts, t ∉ us) : distinct (ts ++ us) := by
  induction ts with
  | nil => exact hu
  | cons t ts ih =>
    exact ⟨fun bad => (memBoth bad).elim ht.1 (dj t List.mem_cons_self),
      ih ht.2 (fun u h => dj u (List.mem_cons_of_mem _ h))⟩

theorem crossDistinct {ts : Rows} {r : Row} (ht : distinct ts) (hr : distinct r) :
    distinct (cross ts r) := by
  induction r with
  | nil => exact True.intro
  | cons x xs ih =>
    apply appendDistinct (prependDistinct x ht) (ih hr.2)
    intro t h h'
    obtain ⟨u,_,rfl⟩ := fromPrepend h
    obtain ⟨y,hy,_,_,e⟩ := fromCross h'
    exact hr.1 ((List.cons.inj e).1.symm ▸ hy)

theorem choicesDistinct (d b g : Nat) : distinct (choices (uniform d b g)) := by
  induction g generalizing b with
  | zero => exact ⟨(fun h => nomatch h),True.intro⟩
  | succ g ih => exact crossDistinct (ih _) (intervalDistinct _ _)

theorem removeOne {t : Row} {ts : Rows} (ht : t ∈ ts) (dj : distinct ts) :
    (negative (skip t) ts).length + 1 = ts.length := by
  have preserved : ∀ us : Rows, t ∉ us → (negative (skip t) us).length = us.length := by
    intro us
    induction us with
    | nil => exact fun _ => rfl
    | cons u us ih =>
      intro h
      rw [negative]
      cases k : skip t u with
      | false =>
        have e := (skipsOnly _ _).mp k
        subst u
        exact (h List.mem_cons_self).elim
      | true =>
        exact congrArg Nat.succ (ih (fun e => h (List.mem_cons_of_mem _ e)))
  induction ts with
  | nil => cases ht
  | cons u us ih =>
    rw [negative]
    cases k : skip t u with
    | false =>
      have e := (skipsOnly _ _).mp k
      subst u
      exact congrArg Nat.succ (preserved us dj.1)
    | true =>
      rcases mem_head_or_tail ht with e|h
      · subst u
        rw [(skipsOnly t t).mpr rfl] at k
        cases k
      · exact congrArg Nat.succ (ih h dj.2)

theorem omittedCount (g d : Nat) {t : Row} (ht : t ∈ choices (uniform d 0 g)) :
    (family g d (skip t)).length + 1 = g + d^g := by
  rw [family,formula,appended,posLength,Nat.add_assoc,removeOne ht (choicesDistinct _ _ _),count]

theorem fourByFour :
    (choices (uniform 4 0 4)).length = 256 ∧
    (family 4 4 (fun _ => true)).length = 260 ∧
    (¬ Satisfiable (family 4 4 (fun _ => true))) ∧
    ∀ t ∈ choices (uniform 4 0 4),
      (family 4 4 (skip t)).length + 1 = 260 ∧ Models (chosen t) (family 4 4 (skip t)) :=
  ⟨count 4 0 4,clauseCount 4 4,full 4 4,fun _ h => ⟨omittedCount 4 4 h,omitted 4 4 h⟩⟩

end Transversal
