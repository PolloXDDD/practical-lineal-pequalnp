import Ram
import Length

/-!
# Incompatibility of a 2n+10 instruction cap with the scalar byte model

The final theorem quantifies over machines. Its conclusion is already true
on a fragment of DIMACS with exactly two clauses. It says nothing about a
higher time constant, packed reads or P versus NP.
-/
namespace DigitSAT
open Ram PrefixSAT

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

private theorem distribute (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem linearOverhead {d : Nat} (hd : 0 < d) :
    2*(d+d+d+15)+10+1 ≤ d*47 := by
  have lin : d+d+d+15 ≤ d*(1+1+1+15) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left 15 hd) _
  have times := Nat.mul_le_mul_left 2 lin
  rw [Nat.mul_comm 2 (d * _), assoc] at times
  have total := Nat.add_le_add (Nat.add_le_add times (Nat.le_mul_of_pos_left 10 hd))
    (Nat.le_mul_of_pos_left 1 hd)
  rw [← Nat.mul_add, ← Nat.mul_add] at total
  exact total

/-- A deliberately loose sufficient number of digits. -/
def threshold (R P : Nat) : Nat := 47*P + (R+256)*(P+1)

theorem tooMany {R P d : Nat} (big : threshold R P < d) :
    (2*(sample d).length+10+1)*P + (R+256)*(P+1) < 2*(d*d)*(P+1) := by
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le _) big
  have lose : (2*(d+d+d+15)+10+1)*P + (R+256)*(P+1) < 2*(d*d) := by
    have bound := Nat.add_le_add (Nat.mul_le_mul_right P (linearOverhead hd))
      (Nat.le_mul_of_pos_left ((R+256)*(P+1)) hd)
    rw [assoc d 47, ← Nat.mul_add] at bound
    exact Nat.lt_of_le_of_lt bound (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left big hd)
      (Nat.le_mul_of_pos_left (d*d) (by decide : 0 < 2)))
  rw [sampleLength, Nat.mul_add 2, Nat.add_assoc (2*(d*d)), Nat.add_assoc (2*(d*d)),
    distribute, Nat.add_assoc, Nat.mul_succ _ P]
  exact Nat.add_lt_add_left lose _

/-- The byte-level obstruction for every language agreeing on this fragment. -/
theorem noBudget {valid sat : Bytes → Prop} (ag : AgreesOnFragment valid sat)
    {R P : Nat} (m : Machine R P) : ¬ Solves m valid sat := by
  intro ok
  let d := threshold R P + 1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨validX,_,s,nd,len,all⟩ := sensitivity ag hd
  have upper := obstruction m ok _ validX (safeSample d) s nd all
  rw [len] at upper
  exact Nat.not_le_of_gt (tooMany (Nat.lt_succ_self (threshold R P))) upper

/-- The guaranteed result on a particular encoded CNF. Stopping and
    reporting the answer are free in this relaxation. -/
def Meets {R P : Nat} (m : Machine R P) (x : Bytes) (f : CNF) : Prop :=
  ∃ t, execute m x (2*x.length+10+1) (m.boot x.length) = some t ∧
    (t.answer = true ↔ Satisfiable f)

/-- A direct statement with no external validity or SAT predicate.
Each input has a header declaring two clauses and the integer value of v
as the maximum identifier. There is no assumption about invalid inputs. -/
theorem impossible {R P : Nat} (m : Machine R P) :
    ¬ (∀ v a xs, numeral v → permitted v a → (∀ t ∈ xs, permitted v t) →
        Meets m (encoded v a xs) (formula a xs)) := by
  intro assumptionOnFiles
  let run := fun x : Bytes => execute m x (2*x.length+10+1) (m.boot x.length)
  let valid := fun x => ∃ t, run x = some t
  let sat := fun x => ∃ t, run x = some t ∧ t.answer = true
  have ag : AgreesOnFragment valid sat := by
    intro v a xs hv ha hx
    obtain ⟨t,ht,ok⟩ := assumptionOnFiles v a xs hv ha hx
    refine ⟨⟨t,ht⟩,?_,?_⟩
    · rintro ⟨u,hu,ans⟩
      have e := Option.some.inj (hu.symm.trans ht)
      subst u
      exact ok.mp ans
    · exact fun h => ⟨t,ht,ok.mpr h⟩
  apply noBudget ag m
  rintro x ⟨t,ht⟩
  refine ⟨t,ht,fun b => ⟨t,ht,b⟩,?_⟩
  rintro ⟨u,hu,b⟩
  have e := Option.some.inj (hu.symm.trans ht)
  subst u
  exact b

end DigitSAT

#print axioms DigitSAT.tooMany
#print axioms DigitSAT.noBudget
#print axioms DigitSAT.impossible
