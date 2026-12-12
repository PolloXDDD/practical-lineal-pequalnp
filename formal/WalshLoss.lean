import Search

/-!
Signed sensitivity under minimization. The cost is the number of
unsatisfied clauses. A single pivot can change each incident clause by
one in only the direction indicated by that occurrence. The effect on
two conditional minima obeys the same bounds with different minimizers.
The modular lift is expressed as equality of natural numbers after
adding multiples to both sides. No subtraction or integer overflow model
is assumed here.
-/
namespace WalshLoss
open PrefixSAT

def hit (a : Assignment) : Clause → Bool
  | [] => false
  | l :: c => if a l.1 = l.2 then true else hit a c

def mark (i : Nat) (b : Bool) : Clause → Bool
  | [] => false
  | l :: c => if l.1 = i ∧ l.2 = b then true else mark i b c

def loss (a : Assignment) : CNF → Nat
  | [] => 0
  | c :: f => (if hit a c then 0 else 1) + loss a f

def degree (i : Nat) (b : Bool) : CNF → Nat
  | [] => 0
  | c :: f => (if mark i b c then 1 else 0) + degree i b f

theorem hitIff (a : Assignment) (c : Clause) : hit a c = true ↔ ClauseHolds a c := by
  induction c with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨_,h,_⟩
      cases h
  | cons l c ih =>
    refine Iff.trans ?_ (clause_iff _ _ _).symm
    rw [hit]
    by_cases h : a l.1 = l.2
    · rw [ite_eq_left h]
      exact ⟨fun _ => .inl h, fun _ => rfl⟩
    · rw [ite_eq_right h]
      exact ih.trans ⟨Or.inr,fun x => x.elim (fun e => (h e).elim) id⟩

theorem zeroIff (a : Assignment) (f : CNF) : loss a f = 0 ↔ Models a f := by
  induction f with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => rfl⟩
  | cons c f ih =>
    refine Iff.trans ?_ (models_iff _ _ _).symm
    rw [loss]
    by_cases h : hit a c = true
    · rw [ite_eq_left h,Nat.zero_add]
      exact ih.trans ⟨fun x => ⟨(hitIff _ _).mp h,x⟩,And.right⟩
    · rw [ite_eq_right h,Nat.add_comm]
      constructor
      · intro eq
        cases eq
      · exact fun x => (h ((hitIff _ _).mpr x.1)).elim

theorem shiftHit (a : Assignment) (i : Nat) (b d : Bool) (c : Clause) :
    hit (write a i b) c = true → mark i b c = true ∨ hit (write a i d) c = true := by
  induction c with
  | nil => intro h; cases h
  | cons l c ih =>
    rw [hit,mark,hit]
    by_cases occurrence : l.1 = i ∧ l.2 = b
    · rw [ite_eq_left occurrence]
      exact fun _ => .inl rfl
    rw [ite_eq_right occurrence]
    by_cases already : write a i d l.1 = l.2
    · rw [ite_eq_left already]
      exact fun _ => .inr rfl
    have miss : ¬ write a i b l.1 = l.2 := by
      intro e
      by_cases atI : l.1 = i
      · rw [write,ite_eq_left atI] at e
        exact occurrence ⟨atI,e.symm⟩
      · rw [write,ite_eq_right atI] at e
        apply already
        rw [write,ite_eq_right atI]
        exact e
    rw [ite_eq_right already,ite_eq_right miss]
    exact ih

theorem shiftClause (a : Assignment) (i : Nat) (b d : Bool) (c : Clause) :
    (if hit (write a i d) c then 0 else 1) ≤
    (if hit (write a i b) c then 0 else 1) + (if mark i b c then 1 else 0) := by
  have h := shiftHit a i b d c
  revert h
  cases hit (write a i d) c <;> cases hit (write a i b) c <;> cases mark i b c <;>
    decide

theorem sensitivity (a : Assignment) (i : Nat) (b d : Bool) (f : CNF) :
    loss (write a i d) f ≤ loss (write a i b) f + degree i b f := by
  induction f with
  | nil => exact Nat.le_refl 0
  | cons c f ih =>
    rw [loss,loss,degree]
    have both := Nat.add_le_add (shiftClause a i b d c) ih
    rw [← Nat.add_assoc, Nat.add_right_comm _ (if mark i b c then 1 else 0),
      Nat.add_assoc _ (if mark i b c then 1 else 0)] at both
    exact both

/-- R fixes any external context. The two optima may occur at
    completely different assignments to the eliminated variables. -/
def Minimum (R : Assignment → Prop) (f : CNF) (i : Nat) (b : Bool) (m : Nat) :=
  (∃ a, R a ∧ loss (write a i b) f = m) ∧ ∀ a, R a → m ≤ loss (write a i b) f

theorem projected {R : Assignment → Prop} {f : CNF} {i u v : Nat} {b d : Bool}
    (hu : Minimum R f i b u) (hv : Minimum R f i d v) : v ≤ u + degree i b f := by
  obtain ⟨a,ha,e⟩ := hu.1
  have h := sensitivity a i b d f
  rw [e] at h
  exact Nat.le_trans (hv.2 a ha) h

theorem cancelLe (k : Nat) {a b : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt k))

theorem cancelEq (k : Nat) {a b : Nat} (h : k + a = k + b) : a = b := by
  exact Nat.le_antisymm (cancelLe k (Nat.le_of_eq h)) (cancelLe k (Nat.le_of_eq h.symm))

/-- r represents x minus y modulo M, using nonnegative witnesses. -/
def Residue (M x y r : Nat) : Prop :=
  r < M ∧ ∃ a b, x + M*a = y + r + M*b

theorem separate {M r a b : Nat} (s : Nat) (h : r < M) (lt : a < b) :
    r + M*a < s + M*b := by
  have step : M + M*a ≤ M*b := by
    rw [Nat.add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left M lt
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h _) (Nat.le_trans step (Nat.le_add_left _ s))

theorem unique {M r s a b : Nat} (hr : r < M) (hs : s < M)
    (h : r + M*a = s + M*b) : r = s := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact (Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (separate s hr lt)).elim
  · subst b
    rw [Nat.add_comm r, Nat.add_comm s] at h
    exact cancelEq _ h
  · exact (Nat.not_lt_of_ge (Nat.le_of_eq h) (separate r hs gt)).elim

/-- The unique offset d is the signed difference u−v plus negative
    degree q. Multiplying it by four gives the shifted Walsh residue. -/
theorem lift {M p q u v r : Nat} (hp : u ≤ v + p) (hq : v ≤ u + q)
    (span : 4 * (p + q) < M) (res : Residue M (4 * (u + q)) (4 * v) r) :
    ∃ d, d ≤ p+q ∧ v + d = u + q ∧ r = 4*d := by
  obtain ⟨d,e⟩ := Nat.le.dest hq
  have cap : d ≤ p + q := by
    apply cancelLe v
    rw [e, ← Nat.add_assoc]
    exact Nat.add_le_add_right hp _
  refine ⟨d,cap,e,?_⟩
  obtain ⟨hr,a,b,h⟩ := res
  rw [← e,Nat.mul_add,Nat.add_assoc,Nat.add_assoc _ r] at h
  exact unique hr (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ cap) span) (cancelEq _ h.symm)

theorem conditionalLift {R : Assignment → Prop} {f : CNF} {i u v r M : Nat}
    (h0 : Minimum R f i false u) (h1 : Minimum R f i true v)
    (span : 4 * (degree i true f + degree i false f) < M)
    (res : Residue M (4*(u+degree i false f)) (4*v) r) :
    ∃ d, d ≤ degree i true f + degree i false f ∧
      v + d = u + degree i false f ∧ r = 4*d :=
  lift (projected h1 h0) (projected h0 h1) span res

theorem lift128 {R : Assignment → Prop} {f : CNF} {i u v r : Nat}
    (h0 : Minimum R f i false u) (h1 : Minimum R f i true v)
    (sparse : degree i true f + degree i false f ≤ 31)
    (res : Residue 128 (4*(u+degree i false f)) (4*v) r) :
    ∃ d, d ≤ degree i true f + degree i false f ∧
      v + d = u + degree i false f ∧ r = 4*d :=
  conditionalLift h0 h1 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 sparse) (by decide)) res

end WalshLoss
#print axioms WalshLoss.zeroIff
#print axioms WalshLoss.sensitivity
#print axioms WalshLoss.conditionalLift
#print axioms WalshLoss.lift128
