import Search

/-!
Arithmetic and semantic lemmas for the packed front end. Events are ordered
least significant first. A terminator and a hit never share a position.
This file does not assume or prove a compiler or a DIMACS parser.
-/
namespace StreamSAT
open PrefixSAT

inductive Event where
  | gap
  | hit
  | stop

open Event

def marker (e : Event) : Nat :=
  match e with
  | stop => 1
  | gap | hit => 0

def signal (e : Event) : Nat :=
  match e with
  | hit => 1
  | gap | stop => 0

def next (e : Event) (b : Bool) : Bool :=
  match e with
  | gap => b
  | hit => true
  | stop => false

def digit (e : Event) (b : Bool) : Nat :=
  match e with
  | gap => b.toNat
  | stop | hit => (!b).toNat

def mask (u : Event → Nat) : List Event → Nat
  | [] => 0
  | e :: es => u e + 2 * mask u es

def carry : List Event → Bool → Bool
  | [], b => b
  | e :: es, b => carry es (next e b)

def low : List Event → Bool → Nat
  | [], _ => 0
  | e :: es, b => digit e b + 2 * low es (next e b)

private theorem times_assoc (x y z : Nat) : x*y*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ,Nat.mul_succ y,Nat.mul_add,ih]

private theorem scale (x y z : Nat) : (x+y)*z = x*z+y*z := by
  rw [Nat.mul_comm (x+y),Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

private theorem strip {a b : Nat} (c : Nat) (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem rearrange (a b c d e : Nat) :
    (a+b+c)+(d+e) = (a+d)+((b+e)+c) := by
  rw [Nat.add_right_comm (a+b) c, Nat.add_assoc a b,
      Nat.add_left_comm b d, ← Nat.add_assoc a d, Nat.add_assoc (a+d)]

theorem bit (e : Event) (b : Bool) :
    marker e + 2 * (next e b).toNat = digit e b + signal e + b.toNat := by
  cases e <;> cases b <;> rfl

theorem balance (es : List Event) (b : Bool) :
    mask marker es + 2^es.length * (carry es b).toNat =
      low es b + (mask signal es + b.toNat) := by
  induction es generalizing b with
  | nil => cases b <;> rfl
  | cons e es ih =>
    rw [mask,mask,low,carry,List.length_cons,Nat.pow_succ,
        Nat.mul_comm _ 2,times_assoc 2,Nat.add_assoc (marker e),
        ← Nat.mul_add,ih,Nat.mul_add,Nat.mul_add]
    calc
      _ = (marker e + 2 * (next e b).toNat) +
          (2 * low es (next e b) + 2 * mask signal es) := by
        rw [← Nat.add_assoc (2 * low _ _),Nat.add_comm (_ + _) (2 * (next _ _).toNat),
            ← Nat.add_assoc]
      _ = _ := by rw [bit,rearrange]

theorem low_bound (es : List Event) (b : Bool) : low es b < 2^es.length := by
  induction es generalizing b with
  | nil => exact Nat.lt_succ_self 0
  | cons e es ih =>
    have d : digit e b ≤ 1 := by
      cases e <;> cases b <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
    have h := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (ih (next e b)))
    rw [Nat.mul_succ] at h
    rw [low,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2]
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_right d _)
    rw [Nat.add_comm 1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h

/-- Specification of a one-guard-bit modular difference. -/
def Difference (es : List Event) (b : Bool) (r : Nat) : Prop :=
  r < 2 * 2^es.length ∧
    (mask marker es = r + (mask signal es + b.toNat) ∨
     2 * 2^es.length + mask marker es = r + (mask signal es + b.toNat))

def word (es : List Event) (b : Bool) : Nat :=
  low es b + 2^es.length * (carry es b).toNat

/-- The word with low bits from the event scan and the outgoing borrow
    in the guard is exactly a modular difference. -/
theorem guarded (es : List Event) (b : Bool) : Difference es b (word es b) := by
  have eq := balance es b
  have h := low_bound es b
  unfold word Difference
  rw [Nat.two_mul]
  cases hc : carry es b with
  | false =>
    rw [hc] at eq
    change mask marker es + 2^es.length * 0 = _ at eq
    rw [Nat.mul_zero,Nat.add_zero] at eq
    exact ⟨Nat.lt_add_right _ h,Or.inl eq⟩
  | true =>
    rw [hc] at eq
    change mask marker es + 2^es.length * 1 = _ at eq
    rw [Nat.mul_one] at eq
    change low es b + 2^es.length * 1 < _ ∧ _
    rw [Nat.mul_one]
    refine ⟨Nat.add_lt_add_right h _, Or.inr ?_⟩
    change _ = low es b + 2^es.length * 1 + _
    rw [Nat.mul_one,Nat.add_assoc,Nat.add_comm (2^es.length) (mask marker es),
        eq,← Nat.add_assoc,Nat.add_comm (2^es.length) (low es b)]

private theorem difference_le {es : List Event} {b : Bool} {x y : Nat}
    (a : Difference es b x) (d : Difference es b y) : x ≤ y := by
  let h := 2 * 2^es.length
  let k := mask signal es + b.toNat
  apply strip k
  rcases a.2 with eq | eq <;> rcases d.2 with eq' | eq'
  · exact Nat.le_of_eq (eq.symm.trans eq')
  · exact Nat.le_trans (Nat.le_of_eq eq.symm)
      (Nat.le_trans (Nat.le_add_left _ h) (Nat.le_of_eq eq'))
  · have small : x+k < h+(y+k) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right a.1 k)
        (Nat.add_le_add_left (Nat.le_add_left k y) h)
    have equal : h+(y+k) = x+k :=
      (congrArg (fun z => h+z) eq'.symm).trans eq
    exact False.elim (Nat.lt_irrefl _ (equal ▸ small))
  · exact Nat.le_of_eq (eq.symm.trans eq')

theorem difference_unique {es : List Event} {b : Bool} {r : Nat}
    (given : Difference es b r) : r = word es b :=
  Nat.le_antisymm (difference_le given (guarded es b)) (difference_le (guarded es b) given)

theorem carry_append (xs ys : List Event) (b : Bool) :
    carry (xs ++ ys) b = carry ys (carry xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons e xs ih =>
    rw [List.cons_append,carry,carry,ih]

theorem low_append (xs ys : List Event) (b : Bool) (q : Nat) :
    low (xs ++ ys) b + 2^(xs ++ ys).length * q =
      low xs b + 2^xs.length * (low ys (carry xs b) + 2^ys.length * q) := by
  induction xs generalizing b with
  | nil =>
    rw [List.nil_append,low,List.length_nil,Nat.pow_zero,Nat.one_mul,Nat.zero_add,carry]
  | cons e xs ih =>
    rw [List.cons_append,low,low,List.length_cons,List.length_cons,carry,
        Nat.pow_succ,Nat.mul_comm _ 2,times_assoc 2,Nat.add_assoc,← Nat.mul_add,ih,
        Nat.pow_succ,Nat.mul_comm _ 2,times_assoc 2,Nat.mul_add,Nat.add_assoc]

/-- At a stop, bit xs.length of the guarded difference equals the negated
    incoming borrow. The equation exhibits the higher and lower bits. -/
theorem endpoint (xs ys : List Event) (b : Bool) :
    low xs b < 2^xs.length ∧
    ∃ q, word (xs ++ stop :: ys) b =
      low xs b + 2^xs.length * ((!(carry xs b)).toNat + 2*q) := by
  refine ⟨low_bound xs b, ?_⟩
  unfold word
  rw [low_append,low,List.length_cons,Nat.pow_succ,
      Nat.mul_comm _ 2,times_assoc 2,Nat.add_assoc (digit _ _),← Nat.mul_add]
  exact ⟨_,rfl⟩

/-- Ignore non-token bytes. Each literal in a clause contributes either
    a hit or a gap. Termination supplies the separate stop event. -/
def tokens (g : Lit → Bool) : Clause → List Event
  | [] => []
  | l :: c => (if g l then hit else gap) :: tokens g c

private theorem stays_hit (g : Lit → Bool) (c : Clause) :
    carry (tokens g c) true = true := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [tokens,carry]
    cases g l <;> exact ih

theorem token_hit (g : Lit → Bool) (c : Clause) :
    carry (tokens g c) false = true ↔ ∃ l ∈ c, g l = true := by
  induction c with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons l c ih =>
    rw [tokens,carry]
    by_cases h : g l = true
    · rw [ite_eq_left h]
      exact ⟨fun _ => ⟨l,.head _,h⟩, fun _ => stays_hit g c⟩
    · rw [ite_eq_right h]
      constructor
      · intro seen
        obtain ⟨j,hj,passed⟩ := ih.mp seen
        exact ⟨j,.tail _ hj,passed⟩
      · rintro ⟨j,hj,passed⟩
        cases hj with
        | head => exact False.elim (h passed)
        | tail _ t => exact ih.mpr ⟨j,t,passed⟩

def hits (a : Assignment) (l : Lit) : Bool := a l.1 == l.2

theorem clause_hit (a : Assignment) (c : Clause) :
    carry (tokens (hits a) c) false = true ↔ ClauseHolds a c := by
  have eq (x y : Bool) : (x == y) = true ↔ x = y := by
    cases x <;> cases y <;> decide
  apply Iff.trans (token_hit _ _)
  constructor
  · rintro ⟨l,h,e⟩
    exact ⟨l,h,(eq _ _).mp e⟩
  · rintro ⟨l,h,e⟩
    exact ⟨l,h,(eq _ _).mpr e⟩

def outside (l : Lit) : Bool := if l.1 < 5 then false else true

theorem core_hit (c : Clause) :
    carry (tokens outside c) false = false ↔ ∀ l ∈ c, l.1 < 5 := by
  constructor
  · intro h l hl
    by_cases inside : l.1 < 5
    · exact inside
    · have seen := (token_hit outside c).mpr ⟨l,hl,ite_eq_right inside⟩
      rw [h] at seen
      cases seen
  · intro h
    cases seen : carry (tokens outside c) false with
    | false => rfl
    | true =>
      obtain ⟨l,hl,e⟩ := (token_hit outside c).mp seen
      unfold outside at e
      rw [ite_eq_left (h l hl)] at e
      cases e

/-- Literal identifiers here are their decimal names minus one. -/
abbrev Lane := Bool × Bool × Bool × Bool × Bool

def lift (s : Lane) : Assignment
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | 3 => s.2.2.2.1
  | _ => s.2.2.2.2

def project (a : Assignment) : Lane := (a 0, a 1, a 2, a 3, a 4)

def CoreModels (s : Lane) (f : CNF) : Prop :=
  ∀ c ∈ f, (∀ l ∈ c, l.1 < 5) → ClauseHolds (lift s) c

theorem agree (a : Assignment) (i : Nat) (h : i < 5) : lift (project a) i = a i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k+5 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 k) h)

theorem uniform_model (a : Assignment) (f : CNF)
    (h : Models a f) (u : ∀ i, 4 ≤ i → a 4 = a i) : Models (lift (project a)) f := by
  intro c hc
  obtain ⟨l,hl,truth⟩ := h c hc
  refine ⟨l,hl,Eq.trans ?_ truth⟩
  match l.1 with
  | 0 | 1 | 2 | 3 => rfl
  | k+4 => exact u (k+4) (Nat.le_add_left 4 k)

theorem accept {s : Lane} {f : CNF} (h : Models (lift s) f) : Satisfiable f :=
  ⟨lift s,h⟩

theorem reject {f : CNF} (h : ∀ s, ¬CoreModels s f) : ¬Satisfiable f := by
  rintro ⟨a,ha⟩
  apply h (project a)
  intro c hc inside
  obtain ⟨l,hl,truth⟩ := ha c hc
  exact ⟨l,hl,(agree a _ (inside l hl)).trans truth⟩

/-- Direct SAT dispatch using clause-end borrow bits. -/
theorem accept_bits {s : Lane} {f : CNF}
    (ok : ∀ c ∈ f, carry (tokens (hits (lift s)) c) false = true) :
    Satisfiable f :=
  accept (s := s) (fun c h => (clause_hit (lift s) c).mp (ok c h))

/-- One failed clause with no outside literals for every lane suffices. -/
theorem reject_bits {f : CNF}
    (failed : ∀ s, ∃ c ∈ f, carry (tokens outside c) false = false ∧
      carry (tokens (hits (lift s)) c) false = false) : ¬Satisfiable f := by
  apply reject
  intro s h
  obtain ⟨c,hc,inside,miss⟩ := failed s
  have seen := (clause_hit _ _).mpr (h c hc ((core_hit c).mp inside))
  rw [miss] at seen
  cases seen

/-- The length cutoff uses the hand-derived cost per front-end block. -/
theorem cap {n blocks : Nat} (enough : 375 ≤ n) (fit : 62*blocks ≤ n+60) :
    100*blocks+60 ≤ 2*n+10 := by
  by_cases small : blocks ≤ 7
  · exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 100 small) 60)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 enough) 10)
  · have many : 8 ≤ blocks := Nat.lt_of_not_ge small
    have extra : 170 ≤ 24*blocks :=
      Nat.le_trans (by decide : 170 ≤ 24*8) (Nat.mul_le_mul_left 24 many)
    apply strip 120
    calc
      _ = 100*blocks + 170 + 10 := by rw [Nat.add_assoc]
      _ ≤ 100*blocks + 24*blocks + 10 :=
        Nat.add_le_add_right (Nat.add_le_add_left extra _) _
      _ = 2*(62*blocks)+10 := by rw [← scale,← times_assoc]
      _ ≤ 2*(n+60)+10 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 fit) _
      _ = _ := by rw [Nat.mul_add,Nat.add_right_comm]

end StreamSAT

#print axioms StreamSAT.bit
#print axioms StreamSAT.balance
#print axioms StreamSAT.low_bound
#print axioms StreamSAT.guarded
#print axioms StreamSAT.difference_unique
#print axioms StreamSAT.carry_append
#print axioms StreamSAT.low_append
#print axioms StreamSAT.endpoint
#print axioms StreamSAT.token_hit
#print axioms StreamSAT.clause_hit
#print axioms StreamSAT.core_hit
#print axioms StreamSAT.agree
#print axioms StreamSAT.uniform_model
#print axioms StreamSAT.accept
#print axioms StreamSAT.reject
#print axioms StreamSAT.accept_bits
#print axioms StreamSAT.reject_bits
#print axioms StreamSAT.cap
