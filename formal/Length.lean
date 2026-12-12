import Sensitive

/-! Size and byte bounds for the counted family, before parsing. -/
namespace DigitSAT
open Ram

theorem headerLen (d : Nat) : (header (copies 9 d)).length = d+9 := by
  unfold header
  rw [lenCat, lenCat, lenAscii, lenCopies]
  change 6 + (d + 3) = d + 9
  rw [Nat.add_comm 6]

theorem bodyLen (d k : Nat) :
    (body (copies 1 d) (copies (copies 1 d) k)).length = k*(d+1) + (d+6) := by
  induction k with
  | zero =>
    rw [copies, body, lenCat, lenCat, lenAscii, lenCopies, Nat.zero_mul, Nat.zero_add]
    change 3 + (d + 3) = d + 6
    rw [Nat.add_comm 3]
  | succ k ih =>
    rw [copies, body, lenCat, lenAscii, lenCopies, List.length_cons, ih, Nat.succ_mul]
    rw [Nat.add_comm _ 1, ← Nat.add_assoc d 1, Nat.add_left_comm (d+1),
        ← Nat.add_assoc]

theorem sampleLength (d : Nat) : (sample d).length = d*d + (d+d+d+15) := by
  unfold sample encoded
  rw [lenCat, headerLen, bodyLen, Nat.mul_succ]
  rw [Nat.add_comm (d+9), Nat.add_assoc (d*d+d), Nat.add_assoc (d*d)]
  rw [Nat.add_assoc d 6, Nat.add_comm 6 (d+9)]
  rw [← Nat.add_assoc d d, Nat.add_assoc (d+d) d 15]

def Safe (x : Bytes) := ∀ i, byteAt x i < 256

theorem safeNil : Safe [] := fun _ => Nat.succ_pos 255

theorem safeCons {b : Nat} {x : Bytes} (hb : b < 256) (h : Safe x) : Safe (b :: x) := by
  intro i
  cases i with
  | zero => exact hb
  | succ i => exact h i

theorem safeTail {x : Bytes} {b : Nat} (h : Safe (b :: x)) : Safe x :=
  fun i => h (i+1)

theorem safeCat {x y : Bytes} (hx : Safe x) (hy : Safe y) : Safe (x ++ y) := by
  induction x with
  | nil => exact hy
  | cons b bs ih => exact safeCons (hx 0) (ih (safeTail hx))

theorem safeDigits {b : Nat} (h : 48+b < 256) (d : Nat) : Safe (ascii (copies b d)) := by
  induction d with
  | zero => exact safeNil
  | succ d ih => exact safeCons h ih

theorem safeHeader (d : Nat) : Safe (header (copies 9 d)) := by
  have h : Safe [32,50,10] :=
    safeCons (by decide) (safeCons (by decide) (safeCons (by decide) safeNil))
  have h' := safeCat (safeDigits (b := 9) (by decide) d) h
  exact safeCons (by decide) (safeCons (by decide) (safeCons (by decide)
    (safeCons (by decide) (safeCons (by decide) (safeCons (by decide) h')))))

theorem safeBody (d k : Nat) : Safe (body (copies 1 d) (copies (copies 1 d) k)) := by
  have hn := safeDigits (b := 1) (by decide) d
  induction k with
  | zero =>
    have h : Safe [32,48,10] :=
      safeCons (by decide) (safeCons (by decide) (safeCons (by decide) safeNil))
    have h2 := safeCat hn h
    exact safeCons (by decide) (safeCons (by decide) (safeCons (by decide) h2))
  | succ k ih =>
    rw [copies, body]
    exact safeCat hn (safeCons (by decide) ih)

theorem safeSample (d : Nat) : Safe (sample d) := safeCat (safeHeader d) (safeBody d d)

end DigitSAT
#print axioms DigitSAT.sampleLength
#print axioms DigitSAT.safeSample
