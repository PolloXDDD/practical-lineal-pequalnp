/- Arithmetic checks for the compact branch in LEDGER.md. These theorems
   concern the derived symbolic charges, independently of program semantics. -/
namespace ProductBudget

def compactBudget (g t : Nat) := 10 + g * 40 + t * (g * 8 + 8)
def shortCharge (g t : Nat) := 22 + g * 30 + t * (g * 8 + 6)

theorem positivePart {g : Nat} (hg : 1 ≤ g) :
    10 + g * 30 ≤ g * 40 := by
  have h := Nat.mul_le_mul_right 10 hg
  rw [Nat.one_mul] at h
  rw [show 40 = 10 + 30 from rfl, Nat.mul_add]
  exact Nat.add_le_add_right h _

theorem negativePart {t g : Nat} (ht : 1 ≤ t) :
    2 + t * (g * 8 + 6) ≤ t * (g * 8 + 8) := by
  have h := Nat.mul_le_mul_right 2 ht
  rw [Nat.one_mul] at h
  rw [show g*8+8 = g*8+6+2 from rfl, Nat.mul_add t (g*8+6) 2,
      Nat.add_comm 2]
  exact Nat.add_le_add_left h _

theorem shortBound {g t : Nat} (hg : 1 ≤ g) (ht : 1 ≤ t) :
    shortCharge g t ≤ compactBudget g t := by
  unfold shortCharge compactBudget
  have h := Nat.add_le_add (positivePart hg) (negativePart (g:=g) ht)
  rw [Nat.add_add_add_comm, show 10+2 = 12 from rfl] at h
  rw [show 22 = 10+12 from rfl, Nat.add_assoc 10 12,
      Nat.add_assoc 10 (12+g*30), Nat.add_assoc 12, Nat.add_assoc 10]
  exact Nat.add_le_add_left h _

/-- Counts of wraps per digit, including the final overflow. -/
def wraps : Nat → Nat
  | 0 => 0
  | g+1 => 4^g + wraps g

def smallCharge (g : Nat) := 23 + g * 33 + 4^g * (g * 4 + 5) + 13 * wraps g

theorem smallBound {g : Nat} (hg : 1 ≤ g) (h : g ≤ 6) :
    smallCharge g ≤ compactBudget g (4^g) := by
  cases g with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hg)
  | succ g =>
    cases g with
    | zero => decide
    | succ g =>
      cases g with
      | zero => decide
      | succ g =>
        cases g with
        | zero => decide
        | succ g =>
          cases g with
          | zero => decide
          | succ g =>
            cases g with
            | zero => decide
            | succ g =>
              cases g with
              | zero => decide
              | succ g =>
                have k : 7 ≤ g+7 := Nat.le_add_left _ _
                exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans k h))

/-- The sum of the four-way odometer increments is at most twice the
    number of rows. This slack suffices for the large compact branch. -/
theorem carryBound (g : Nat) : 4 * wraps g ≤ 4^g * 2 := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [wraps, Nat.mul_add, Nat.pow_succ, Nat.mul_comm 4 (4^g)]
    have a : 4^g * 2 ≤ 4^g * 4 := Nat.mul_le_mul_left _ (by decide)
    rw [Nat.mul_two]
    exact Nat.add_le_add_left (Nat.le_trans ih a) _

/-- Upper bound after charging all visited digits at nine steps apiece. -/
def wideCharge (g : Nat) := 42 + g*30 + (4^g * (g*8 - 18) + 4 * wraps g * 9)

theorem minusThenAdd {m n : Nat} (h : n ≤ m) : m - n + n = m := by
  induction n generalizing m with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ m =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

theorem wideBound {g : Nat} (hg : 7 ≤ g) :
    wideCharge g ≤ compactBudget g (4^g) := by
  have a := Nat.mul_le_mul_right 10 hg
  have c : 32 ≤ g * 10 := Nat.le_trans (by decide : 32 ≤ 7*10) a
  have start : 42 + g*30 ≤ 10 + g*40 := by
    rw [show 42 = 10+32 from rfl, Nat.add_assoc, show 40 = 10+30 from rfl,
        Nat.mul_add g 10 30]
    exact Nat.add_le_add_left (Nat.add_le_add_right c _) _
  have b : 18 ≤ g*8 := Nat.le_trans (by decide : 18 ≤ 7*8)
    (Nat.mul_le_mul_right _ hg)
  have step := Nat.mul_le_mul_right 9 (carryBound g)
  rw [Nat.mul_two, Nat.mul_comm (4^g + 4^g) 9, Nat.mul_add 9, Nat.mul_comm 9] at step
  have step' : 4*wraps g*9 ≤ 4^g * 18 := by
    rw [show 18 = 9+9 from rfl, Nat.mul_add]
    exact step
  unfold wideCharge compactBudget
  apply Nat.add_le_add start
  apply Nat.le_trans (Nat.add_le_add_left step' _)
  rw [← Nat.mul_add, minusThenAdd b]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

#print axioms positivePart
#print axioms negativePart
#print axioms shortBound
#print axioms smallBound
#print axioms carryBound
#print axioms minusThenAdd
#print axioms wideBound
end ProductBudget
