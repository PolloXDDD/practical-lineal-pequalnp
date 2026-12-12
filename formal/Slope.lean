import Budget

/-! A division-free worst-case slope bound. The length sequence is explicit.
    No asymptotic or average-case hypotheses about the solver are needed. -/
namespace DigitSAT
open Ram

private theorem times3 (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

private theorem dist (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem rawBound {valid sat : Bytes → Prop} (ag : AgreesOnFragment valid sat)
    {R P : Nat} {m : Machine R P} {budget : Nat → Nat}
    (ok : SolvesIn m valid sat budget) {d : Nat} (hd : 0 < d) :
    2*(d*d)*(P+1) ≤ (budget (sample d).length + 1)*P + (R+256)*(P+1) := by
  obtain ⟨validX,_,s,nd,len,all⟩ := sensitivity ag hd
  have upper := obstructionIn m ok _ validX (safeSample d) s nd all
  rw [len] at upper
  exact upper

/-- Sufficient d for a slope with integer numerator c and denominator q.
    b is the additive constant *after* multiplication by q. -/
def slack (P R c q b : Nat) := (c*18+b+q)*P + q*((R+256)*(P+1))

private theorem lessOverhead {P R c q b d : Nat} (big : slack P R c q b < d) :
    (c*(d+d+d+15)+b+q)*P + q*((R+256)*(P+1)) < d*d := by
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le _) big
  have lin : d+d+d+15 ≤ d*(1+1+1+15) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left 15 hd) _
  have times := Nat.mul_le_mul_left c lin
  rw [← times3, Nat.mul_comm c d, times3] at times
  have total := Nat.add_le_add (Nat.add_le_add times (Nat.le_mul_of_pos_left b hd))
    (Nat.le_mul_of_pos_left q hd)
  rw [← Nat.mul_add, ← Nat.mul_add] at total
  have sum := Nat.add_le_add (Nat.mul_le_mul_right P total)
    (Nat.le_mul_of_pos_left (q*((R+256)*(P+1))) hd)
  rw [times3 d _ P, ← Nat.mul_add] at sum
  exact Nat.lt_of_le_of_lt sum (Nat.mul_lt_mul_of_pos_left big hd)

/-- If c/q < 2(P+1)/P, every sufficiently large d violates the linear cap
    on the explicit length d²+3d+15. -/
theorem slope {valid sat : Bytes → Prop} (ag : AgreesOnFragment valid sat)
    {R P : Nat} {m : Machine R P} {budget : Nat → Nat}
    (ok : SolvesIn m valid sat budget) {c q b d : Nat}
    (gap : c*P < q*(2*(P+1))) (big : slack P R c q b < d) :
    c*(sample d).length + b < q*budget (sample d).length := by
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le _) big
  have cap := Nat.mul_le_mul_left q (rawBound ag ok hd)
  rw [Nat.mul_comm 2 (d*d), times3 (d*d), ← times3 q (d*d), Nat.mul_comm q (d*d),
    times3 (d*d), Nat.mul_add q (_ * P), ← times3 q _ P, Nat.mul_succ q] at cap
  have low := Nat.mul_le_mul_left (d*d) (show c*P + 1 ≤ q*(2*(P+1)) from gap)
  rw [Nat.mul_succ] at low
  apply Nat.lt_of_not_ge
  intro cheap
  have up := Nat.add_le_add_right (Nat.mul_le_mul_right P (Nat.add_le_add_right cheap q))
    (q*((R+256)*(P+1)))
  have combined := Nat.le_trans (Nat.le_trans low cap) up
  rw [sampleLength, Nat.mul_add c, Nat.add_assoc (c*(d*d)), Nat.add_assoc (c*(d*d)),
    dist, Nat.mul_comm c (d*d), times3 (d*d), Nat.add_assoc] at combined
  exact Nat.not_le_of_gt (Nat.add_lt_add_left (lessOverhead big) _) combined

/-- Violation at arbitrarily large encoded lengths. -/
theorem arbitrarilyLarge {valid sat : Bytes → Prop} (ag : AgreesOnFragment valid sat)
    {R P : Nat} {m : Machine R P} {budget : Nat → Nat}
    (ok : SolvesIn m valid sat budget) {c q : Nat}
    (gap : c*P < q*(2*(P+1))) (b N : Nat) :
    ∃ n, N ≤ n ∧ c*n+b < q*budget n := by
  let d := slack P R c q b + N + 1
  have hd : slack P R c q b < d := Nat.succ_le_succ (Nat.le_add_right _ _)
  have dn : N ≤ d := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)
  refine ⟨(sample d).length, ?_, slope ag ok gap hd⟩
  rw [sampleLength]
  exact Nat.le_trans dn (Nat.le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos _))
    (Nat.le_add_right _ _))

theorem beatsDouble {valid sat : Bytes → Prop} (ag : AgreesOnFragment valid sat)
    {R P : Nat} {m : Machine R P} {budget : Nat → Nat}
    (ok : SolvesIn m valid sat budget) (b N : Nat) :
    ∃ n, N ≤ n ∧ 2*n+b < budget n := by
  have h : 2*P < 1*(2*(P+1)) := by
    rw [Nat.one_mul, Nat.mul_succ]
    exact Nat.lt_add_of_pos_right (by decide : 0 < 2)
  obtain ⟨n,hn,hb⟩ := arbitrarilyLarge ag ok h b N
  rw [Nat.one_mul] at hb
  exact ⟨n,hn,hb⟩

end DigitSAT
#print axioms DigitSAT.slope
#print axioms DigitSAT.arbitrarilyLarge
#print axioms DigitSAT.beatsDouble
