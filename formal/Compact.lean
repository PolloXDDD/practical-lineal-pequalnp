import Scalar

/-!
# All sufficiently large lengths, with one-digit literals on the base file

The positive clause is a sequence of k+1 copies of 1. Each space between
two occurrences can be replaced by a 1, merging them into a fresh positive
literal 111. A trailing negative unit forces 1 false. The two allowed values
for the header bound fill both length parities. No parser is assumed.
-/

namespace Compact

open PrefixSAT DigitSAT Ram

def bound : Bool → Name
  | false => [1,1,1]
  | true => [1,1,1,1]

def extra : Bool → Nat
  | false => 0
  | true => 1

def short (t : Name) : Prop := t = [1] ∨ t = [2] ∨ t = [1,1,1]

def file (e : Bool) (xs : List Name) := encoded (bound e) [1] xs

def base (e : Bool) (k : Nat) := file e (copies [1] (k+1))

private theorem asNumeral {d : Nat} {t : Name} (hd : 0 < d) (h : narrow d t) : numeral t :=
  ⟨h.1.symm ▸ hd, fun u hu => ⟨(h.2 u hu).1,
    Nat.le_trans (h.2 u hu).2 (by decide : 2 ≤ 9)⟩⟩

theorem legalHeader (e : Bool) : numeral (bound e) := by
  cases e
  · exact asNumeral (by decide : 0 < 3) (ones 3)
  · exact asNumeral (by decide : 0 < 4) (ones 4)

theorem legalName (e : Bool) {t : Name} (h : short t) : permitted (bound e) t := by
  rcases h with rfl | rfl | rfl
  · exact ⟨asNumeral (by decide : 0 < 1) (ones 1),by decide,by cases e <;> decide⟩
  · exact ⟨asNumeral (by decide : 0 < 1) (consNarrow (by decide) (ones 0)),
      by decide,by cases e <;> decide⟩
  · exact ⟨asNumeral (by decide : 0 < 3) (ones 3),by decide,by cases e <;> decide⟩

private theorem allShort {t : Name} {k : Nat} (h : t ∈ copies [1] k) : short t :=
  .inl (inCopies h)

private theorem consShort {t : Name} {xs : List Name}
    (h : short t) (hs : ∀ z ∈ xs, short z) : ∀ z ∈ t :: xs, short z := by
  intro z hz
  rcases mem_head_or_tail hz with eq | ht
  · subst z; exact h
  · exact hs _ ht

def Raised (x : Bytes) : Prop :=
  ∃ xs, x = body [1] xs ∧ (∀ t ∈ xs, short t) ∧ ∃ t ∈ xs, value [1] < value t

private theorem keepRaised (x : Bytes) (h : Raised x) : Raised (49 :: 32 :: x) := by
  obtain ⟨xs,rfl,hs,t,ht,hv⟩ := h
  exact ⟨[1] :: xs,rfl,consShort (.inl rfl) hs,t,List.mem_cons_of_mem _ ht,hv⟩

private theorem digit (k : Nat) : Raised (50 :: 32 :: body [1] (copies [1] k)) :=
  ⟨[2] :: copies [1] k,rfl,consShort (.inr (.inl rfl)) (fun _ h => allShort h),
    [2],List.mem_cons_self,by decide⟩

private theorem merge (k : Nat) :
    Raised (49 :: 49 :: body [1] (copies [1] (k+1))) :=
  ⟨[1,1,1] :: copies [1] k,rfl,consShort (.inr (.inr rfl)) (fun _ h => allShort h),
    [1,1,1],List.mem_cons_self,by decide⟩

theorem bodyChanges (k : Nat) :
    Many (body [1] (copies [1] (k+1))) Raised (2*k+1) := by
  induction k with
  | zero => exact newPosition 49 50 (manyZero _ _) (digit 0)
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_right_comm (2*k) 2]
    exact newPosition 49 50 (newPosition 32 49 (manyMap ih keepRaised) (merge k)) (digit (k+1))

def SatisfyingFile (e : Bool) (x : Bytes) : Prop :=
  ∃ xs, x = file e xs ∧ (∀ t ∈ xs, short t) ∧ Satisfiable (formula [1] xs)

theorem changes (e : Bool) (k : Nat) : Many (base e k) (SatisfyingFile e) (2*k+1) := by
  apply before (header (bound e))
  apply manyMap (bodyChanges k)
  rintro x ⟨xs,rfl,hs,t,ht,hv⟩
  exact ⟨xs,rfl,hs,witness ht hv⟩

theorem baseLength (e : Bool) (k : Nat) :
    (base e k).length = 21 + (2*k + extra e) := by
  unfold base file encoded
  rw [lenCat, show [1] = copies 1 1 from rfl, bodyLen, Nat.succ_mul, Nat.mul_comm k,
    Nat.add_assoc (2*k), Nat.add_left_comm]
  cases e
  · change 2*k + 21 = 21 + (2*k + 0)
    exact Nat.add_comm _ _
  · change 2*k + 22 = 21 + (2*k + 1)
    rw [Nat.add_left_comm 21]

private theorem splitLength (m : Nat) : ∃ k e, m = 2*k + extra e := by
  induction m with
  | zero => exact ⟨0,false,rfl⟩
  | succ m ih =>
    obtain ⟨k,e,rfl⟩ := ih
    cases e
    · exact ⟨k,true,rfl⟩
    · refine ⟨k+1,false,?_⟩
      rw [Nat.mul_succ]
      rfl

theorem everyLength {n : Nat} (hn : 21 ≤ n) :
    ∃ e k, (base e k).length = n ∧ n ≤ (2*k+1) + 21 := by
  obtain ⟨m,rfl⟩ := Nat.le.dest hn
  obtain ⟨k,e,rfl⟩ := splitLength m
  refine ⟨e,k,baseLength e k,?_⟩
  rw [Nat.add_comm 21]
  exact Nat.add_le_add_right (Nat.add_le_add_left (by cases e <;> decide : extra e ≤ 1) _) _

/- Track the exact finite alphabet, including 0 as the default out-of-bounds
value of the enlarged machine. The concrete boot state adds only the length
to this set, regardless of the number of registers in the program. -/

def letters : List Nat := [0,10,32,45,48,49,50,99,102,110,112]

private def membership (i : Nat) : (l : List Nat) → Decidable (i ∈ l)
  | [] => .isFalse (fun h => nomatch h)
  | a :: l =>
    match Nat.decEq i a with
    | .isTrue h => .isTrue (h.symm ▸ List.mem_cons_self)
    | .isFalse ne =>
      match membership i l with
      | .isTrue h => .isTrue (List.mem_cons_of_mem _ h)
      | .isFalse missed => .isFalse (fun h => (mem_head_or_tail h).elim ne missed)

local instance (priority := 2000) (i : Nat) (l : List Nat) : Decidable (i ∈ l) := membership i l

def Bounded (x : Bytes) := ∀ i, byteAt x i ∈ letters ∧ byteAt x i < 256

private theorem empty : Bounded [] := by
  intro i
  change 0 ∈ letters ∧ 0 < 256
  decide

private theorem attach {a : Nat} {x : Bytes} (ha : a ∈ letters ∧ a < 256)
    (hx : Bounded x) : Bounded (a :: x) := by
  intro i
  cases i with
  | zero => exact ha
  | succ i => exact hx i

private theorem digits (k : Nat) : Bounded (body [1] (copies [1] k)) := by
  induction k with
  | zero =>
    change Bounded [48,10,45,49,32,48,10]
    repeat apply attach (by decide)
    exact empty
  | succ k ih =>
    change Bounded (49 :: 32 :: body [1] (copies [1] k))
    exact attach (by decide) (attach (by decide) ih)

theorem alphabet (e : Bool) (k : Nat) : Bounded (base e k) := by
  cases e
  · change Bounded (112 :: 32 :: 99 :: 110 :: 102 :: 32 :: 49 :: 49 :: 49 ::
      32 :: 50 :: 10 :: body [1] (copies [1] (k+1)))
    repeat apply attach (by decide)
    exact digits _
  · change Bounded (112 :: 32 :: 99 :: 110 :: 102 :: 32 :: 49 :: 49 :: 49 ::
      49 :: 32 :: 50 :: 10 :: body [1] (copies [1] (k+1)))
    repeat apply attach (by decide)
    exact digits _

variable {R P : Nat}

private theorem unwrap {z : Option Trace} {t : Trace} {f : Trace → Trace}
    (h : z.map f = some t) : ∃ u, z = some u ∧ t = f u := by
  cases z with
  | none => cases h
  | some u =>
    cases h
    exact ⟨u,rfl,rfl⟩

/-- A refinement of the source accounting argument to the actual alphabet. -/
theorem provenance (m : Machine R P) {x : Bytes} (small : Bounded x)
    {f : Nat} {s : m.State} {t : Trace} (run : execute m x f s = some t) :
    ∀ i ∈ t.queries, i ∈ letters ∨ i ∈ m.regs s ∨ i ∈ t.writes := by
  induction f generalizing s t with
  | zero => cases run
  | succ f ih =>
    rw [execute] at run
    cases op : m.act s with
    | stop b =>
      rw [op] at run
      cases run
      intro i h
      cases h
    | read i ready next advance fresh =>
      rw [op] at run
      dsimp only at run
      obtain ⟨u,hu,rfl⟩ := unwrap run
      intro j hj
      rcases mem_head_or_tail hj with e | h
      · subst j; exact .inr (.inl ready)
      · rcases ih hu j h with low | reg | written
        · exact .inl low
        · rcases fresh _ _ reg with old | new
          · exact .inr (.inl old)
          · exact .inl (new.symm ▸ (small i).1)
        · exact .inr (.inr written)
    | localOp v next advance fresh =>
      rw [op] at run
      dsimp only at run
      obtain ⟨u,hu,rfl⟩ := unwrap run
      intro i hi
      rcases ih hu i hi with low | reg | written
      · exact .inl low
      · rcases fresh _ reg with old | new
        · exact .inr (.inl old)
        · subst i; exact .inr (.inr List.mem_cons_self)
      · exact .inr (.inr (List.mem_cons_of_mem _ written))
    | jump next preserve =>
      rw [op] at run
      dsimp only at run
      obtain ⟨u,hu,rfl⟩ := unwrap run
      intro i hi
      rcases ih hu i hi with low | reg | written
      · exact .inl low
      · exact .inr (.inl (preserve i reg))
      · exact .inr (.inr written)

/-- A scalar program of any register count starts with only zero and n. -/
theorem charges (p : Scalar.Program R P) {x : Bytes} (small : Bounded x)
    {f : Nat} {t : Trace}
    (run : execute (Scalar.machine p) x f (Scalar.boot p x.length) = some t)
    {s : List Nat} (nd : s.Nodup) (read : ∀ i ∈ s, i ∈ t.queries) :
    2*s.length ≤ t.straight + 12 := by
  have covered : ∀ i ∈ s, i ∈ t.writes ++ (x.length :: letters) := by
    intro i hi
    rcases provenance _ small run i (read i hi) with low | reg | written
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ low)
    · apply List.mem_append_right
      rcases Scalar.bootOrigin p _ _ reg with rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
    · exact List.mem_append_left _ written
  have count := enough_space nd covered
  rw [lenCat] at count
  rw [Nat.two_mul, Trace.straight, Nat.add_assoc]
  exact Nat.add_le_add (enough_space nd read) count

/-- Correctness required only on the three allowed positive literal names
and at just one byte length. Files outside that length impose no conditions. -/
def CorrectAt (p : Scalar.Program R P) (n T : Nat) : Prop :=
  ∀ (e : Bool) (xs : List Name), (∀ t ∈ xs, short t) → (file e xs).length = n →
    ∃ b, Scalar.decideBytes p (file e xs) T = some b ∧
      (b = true ↔ Satisfiable (formula [1] xs))

theorem restrict (p : Scalar.Program R P) {valid sat : Bytes → Prop} {budget : Nat → Nat}
    (ag : AgreesOnFragment valid sat) (ok : Scalar.CorrectIn p valid sat budget) (n : Nat) :
    CorrectAt p n (budget n) := by
  intro e xs hs len
  obtain ⟨hx,hf⟩ := ag (bound e) [1] xs (legalHeader _) (legalName _ (.inl rfl))
    (fun t h => legalName _ (hs t h))
  obtain ⟨b,run,hb⟩ := ok _ hx
  change (encoded (bound e) [1] xs).length = n at len
  rw [len] at run
  exact ⟨b,run,hb.trans hf⟩

private theorem traceOf {p : Scalar.Program R P} {e : Bool} {xs : List Name} {n T : Nat}
    (ok : CorrectAt p n T) (hs : ∀ t ∈ xs, short t) (len : (file e xs).length = n) :
    ∃ t, execute (Scalar.machine p) (file e xs) (T+1) (Scalar.boot p n) = some t ∧
      (t.answer = true ↔ Satisfiable (formula [1] xs)) := by
  obtain ⟨b,run,hb⟩ := ok e xs hs len
  unfold Scalar.decideBytes at run
  rw [len] at run
  obtain ⟨t,ht,ans⟩ := Scalar.simulate p _ _ _ _ run
  exact ⟨t,ht,ans.symm ▸ hb⟩

private theorem hit {p : Scalar.Program R P} {e : Bool} {k n T : Nat} {t : Trace}
    (ok : CorrectAt p n T) (len : (base e k).length = n)
    (run : execute (Scalar.machine p) (base e k) (T+1) (Scalar.boot p n) = some t)
    (no : t.answer ≠ true) {i : Nat} {y : Bytes}
    (near : Near (base e k) y i) (good : SatisfyingFile e y) : i ∈ t.queries := by
  by_cases seen : i ∈ t.queries
  · exact seen
  obtain ⟨xs,rfl,hs,yes⟩ := good
  have same := replay _ _ (file e xs) _ _ _ run
    (fun j hj => near.2 j (fun eq => seen (eq ▸ hj)))
  obtain ⟨u,hu,ans⟩ := traceOf ok hs (near.1.trans len)
  have eq := Option.some.inj (hu.symm.trans same)
  subst u
  exact (no (ans.mpr yes)).elim

private theorem distribute (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

/-- Division-free instruction bound at *every* length n ≥ 21. -/
theorem lower {p : Scalar.Program R P} {n T : Nat}
    (hn : 21 ≤ n) (ok : CorrectAt p n T) :
    2*n*(P+1) ≤ (T+1)*P + 54*(P+1) := by
  obtain ⟨e,k,len,slack⟩ := everyLength hn
  obtain ⟨t,run,hb⟩ := traceOf ok (fun _ h => allShort h) len
  have no : t.answer ≠ true := fun yes => conflict _ _ (hb.mp yes)
  obtain ⟨s,nd,ls,flips⟩ := changes e k
  have all : ∀ i ∈ s, i ∈ t.queries := by
    intro i hi
    obtain ⟨y,near,good⟩ := flips i hi
    exact hit ok len run no near good
  have counted := charges p (alphabet e k) (len.symm ▸ run) nd all
  rw [ls] at counted
  have work : 2*n ≤ t.straight + 54 := by
    have large := Nat.mul_le_mul_left 2 slack
    rw [Nat.mul_add] at large
    have bound := Nat.add_le_add_right counted (2*21)
    rw [Nat.add_assoc] at bound
    exact Nat.le_trans large bound
  have a := account _ _ (fun i => (alphabet e k i).2) _ _ _ run
  have total := Nat.mul_le_mul_right (P+1) work
  rw [distribute] at total
  have time : t.cost+1 ≤ T+1 := a.cost
  exact Nat.le_trans total (Nat.add_le_add_right
    (Nat.le_trans (control a) (Nat.mul_le_mul_right P time)) _)

/-- No register-count parameter appears in the sufficient threshold. -/
theorem impossibleAt {p : Scalar.Program R P} {n b : Nat}
    (hn : 21 ≤ n) (big : (b+1)*P + 54*(P+1) < 2*n) :
    ¬ CorrectAt p n (2*n+b) := by
  intro ok
  have h := lower hn ok
  rw [Nat.mul_succ (2*n), Nat.add_assoc (2*n) b, distribute (2*n), Nat.add_assoc] at h
  exact Nat.not_le_of_gt (Nat.add_lt_add_left big _) h

theorem beatsDouble {p : Scalar.Program R P} {valid sat : Bytes → Prop} {budget : Nat → Nat}
    (ag : AgreesOnFragment valid sat) (ok : Scalar.CorrectIn p valid sat budget)
    {n b : Nat} (hn : 21 ≤ n) (big : (b+1)*P + 54*(P+1) < 2*n) : 2*n+b < budget n := by
  have h := lower hn (restrict p ag ok n)
  apply Nat.lt_of_not_ge
  intro cheap
  have up := Nat.add_le_add_right (Nat.mul_le_mul_right P (Nat.add_le_add_right cheap 1))
    (54*(P+1))
  have bad := Nat.le_trans h up
  rw [Nat.mul_succ (2*n), Nat.add_assoc (2*n) b, distribute (2*n), Nat.add_assoc] at bad
  exact Nat.not_le_of_gt (Nat.add_lt_add_left big _) bad

end Compact

#print axioms Compact.changes
#print axioms Compact.everyLength
#print axioms Compact.charges
#print axioms Compact.lower
#print axioms Compact.impossibleAt
#print axioms Compact.beatsDouble
