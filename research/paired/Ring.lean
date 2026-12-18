import Search

/-! The recognized conjunction as ordinary CNF. Natural names match the
positive integers of the external code. Entry zero is unused. -/
namespace Paired
open PrefixSAT

structure Link where
  param : Nat
  a : Bool
  b : Bool

def w (i : Nat) := 2*i + 1
def z (i : Nat) := 2*i + 2

def next (i : Nat) : List Link → Nat
  | [] => 0
  | _ :: _ => i+1

def put (x y t : Nat) (v : Bool) (f : CNF) : CNF :=
  [(x,true), (y,true), (t,v)] ::
  [(x,true), (y,false), (t,!v)] ::
  [(x,false), (y,true), (t,!v)] ::
  [(x,false), (y,false), (t,v)] :: f

def formula (i : Nat) : List Link → CNF
  | [] => []
  | l :: ls => put (w i) (z i) (z l.param) l.a
                (put (w i) (z (next i ls)) (z l.param) l.b (formula (i+1) ls))

def parity : List Link → Bool
  | [] => false
  | l :: ls => (l.a ^^ l.b) ^^ parity ls

def hit (a : Assignment) : Clause → Bool
  | [] => false
  | l :: ls => decide (a l.1 = l.2) || hit a ls

def pass (a : Assignment) : CNF → Bool
  | [] => true
  | c :: f => hit a c && pass a f

theorem andT (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem orT (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem hits (a : Assignment) (c : Clause) : hit a c = true ↔ ClauseHolds a c := by
  induction c with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨_,h,_⟩
      cases h
  | cons l c ih =>
    rw [hit]
    exact (orT _ _).trans ((or_congr ⟨of_decide_eq_true,decide_eq_true⟩ ih).trans
      (clause_iff _ _ _).symm)

theorem passed (a : Assignment) (f : CNF) : pass a f = true ↔ Models a f := by
  induction f with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | cons c f ih =>
    rw [pass]
    exact (andT _ _).trans ((and_congr (hits a c) ih).trans (models_iff _ _ _).symm)

def clauseBits (x y t a b c : Bool) : Bool :=
  decide (x = a) || (decide (y = b) || (decide (t = c) || false))

theorem table (x y t v b : Bool) :
    (clauseBits x y t true true v &&
    (clauseBits x y t true false (!v) &&
    (clauseBits x y t false true (!v) &&
    (clauseBits x y t false false v && b)))) =
      (decide ((x ^^ y ^^ t) = v) && b) := by
  cases x <;> cases y <;> cases t <;> cases v <;> cases b <;> rfl

theorem putPass (a : Assignment) (x y t : Nat) (v : Bool) (f : CNF) :
    pass a (put x y t v f) =
      (decide ((a x ^^ a y ^^ a t) = v) && pass a f) := by
  exact table (a x) (a y) (a t) v (pass a f)

theorem pairPass (a : Assignment) (i : Nat) (l : Link) (ls : List Link) :
    pass a (formula i (l::ls)) = true ↔
    (a (w i) ^^ a (z i) ^^ a (z l.param)) = l.a ∧
    (a (w i) ^^ a (z (next i ls)) ^^ a (z l.param)) = l.b ∧
    pass a (formula (i+1) ls) = true := by
  rw [formula, putPass, putPass]
  exact (andT _ _).trans (and_congr ⟨of_decide_eq_true,decide_eq_true⟩
    ((andT _ _).trans (and_congr ⟨of_decide_eq_true,decide_eq_true⟩ Iff.rfl)))

theorem cancel (x y u p tail : Bool) :
    (((x ^^ y ^^ p) ^^ (x ^^ u ^^ p)) ^^ (u ^^ tail)) = (y ^^ tail) := by
  cases x <;> cases y <;> cases u <;> cases p <;> cases tail <;> rfl

theorem necessity (a : Assignment) (i : Nat) (l : Link) (ls : List Link)
    (h : pass a (formula i (l::ls)) = true) :
    parity (l :: ls) = (a (z i) ^^ a (z 0)) := by
  induction ls generalizing i l with
  | nil =>
    obtain ⟨ha,hb,_⟩ := (pairPass _ _ _ _).mp h
    rw [parity,← ha,← hb]
    have eq := cancel (a (w i)) (a (z i)) (a (z 0)) (a (z l.param)) (a (z 0))
    have self : ∀ x : Bool, (x ^^ x) = false := by intro x; cases x <;> rfl
    rw [self] at eq
    exact eq
  | cons r rs ih =>
    obtain ⟨ha,hb,hr⟩ := (pairPass _ _ _ _).mp h
    rw [parity,← ha,← hb,ih _ _ hr]
    exact cancel (a (w i)) (a (z i)) (a (z (i+1))) (a (z l.param)) (a (z 0))

def suffix (ls : List Link) : Nat → List Link
  | 0 => ls
  | i+1 => (suffix ls i).tail

def even (ls : List Link) (i : Nat) := parity (suffix ls i)
def odd (ls : List Link) (i : Nat) : Bool :=
  match suffix ls i with
  | [] => false
  | l :: _ => l.a ^^ even ls i ^^ even ls l.param

def index : Nat → Bool × Nat
  | 0 => (false,0)
  | 1 => (true,0)
  | n+2 => ((index n).1, (index n).2 + 1)

def witness (ls : List Link) (j : Nat) : Bool :=
  if (index (j-1)).1 then even ls (index (j-1)).2 else odd ls (index (j-1)).2

theorem indexW (i : Nat) : index (2*i) = (false,i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,index,ih]

theorem indexZ (i : Nat) : index (2*i + 1) = (true,i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_right_comm,index,ih]

theorem witnessW (ls : List Link) (i : Nat) : witness ls (w i) = odd ls i := by
  change (if (index (2*i)).1 then even ls (index (2*i)).2 else odd ls (index (2*i)).2) = _
  rw [indexW]
  rfl

theorem witnessZ (ls : List Link) (i : Nat) : witness ls (z i) = even ls i := by
  change (if (index (2*i+1)).1 then even ls (index (2*i+1)).2 else odd ls (index (2*i+1)).2) = _
  rw [indexZ]
  rfl

theorem choice (a b p t : Bool) :
    let y := (a ^^ b) ^^ t
    let x := a ^^ y ^^ p
    (x ^^ y ^^ p) = a ∧ (x ^^ t ^^ p) = b := by
  cases a <;> cases b <;> cases p <;> cases t <;> decide

theorem suffixPass (all ls : List Link) (i : Nat) (h : suffix all i = ls)
    (cyc : parity all = false) : pass (witness all) (formula i ls) = true := by
  induction ls generalizing i with
  | nil => rfl
  | cons l ls ih =>
    have nx : suffix all (i+1) = ls := by rw [suffix,h]; rfl
    have endval : even all (next i ls) = parity ls := by
      cases ls with
      | nil => exact cyc
      | cons a as => exact congrArg parity nx
    have value : even all i = ((l.a ^^ l.b) ^^ parity ls) := congrArg parity h
    have wval : odd all i = (l.a ^^ even all i ^^ even all l.param) := by
      unfold odd
      rw [h]
    apply (pairPass _ _ _ _).mpr
    rw [witnessW,witnessZ,witnessZ,witnessZ,wval,value,endval]
    have e := choice l.a l.b (even all l.param) (parity ls)
    exact ⟨e.1,e.2,ih _ nx⟩

theorem correct (ls : List Link) : Satisfiable (formula 0 ls) ↔ parity ls = false := by
  constructor
  · rintro ⟨a,ha⟩
    cases ls with
    | nil => rfl
    | cons l ls =>
      have e := necessity _ _ _ _ ((passed _ _).mpr ha)
      rw [e]
      cases a (z 0) <;> rfl
  · intro cyc
    exact ⟨witness ls,(passed _ _).mp (suffixPass ls _ 0 rfl cyc)⟩

def cost (x y u p a b : Bool) : Nat :=
  (if (x ^^ y ^^ p) = a then 0 else 1) +
  (if (x ^^ u ^^ p) = b then 0 else 1)

theorem projected (y u p a b : Bool) :
    Nat.min (cost false y u p a b) (cost true y u p a b) =
      (if (y ^^ u) = (a ^^ b) then 0 else 1) := by
  cases y <;> cases u <;> cases p <;> cases a <;> cases b <;> decide

/-- g links, k extended wire occurrences, d total wire payload words,
    m total payload length of one parameter per link, h long parameters. -/
def charge (g k d m h : Nat) := 169*g + 4*k + 8*d + (60*m-22*h) + 8
def bytes (g d m : Nat) := 4 * (32*g + d + 8*m)

theorem assoc (a b c : Nat) : a * (b * c) = (a*b)*c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_add,ih,Nat.mul_succ]

theorem sumMul (a b c : Nat) : (a + b) * c = a*c + b*c := by
  rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem directBound (g k d m h : Nat) (hk : k ≤ 16*g) :
    charge g k d m h + 23*g ≤ 2 * bytes g d m + 8 := by
  rw [charge,bytes,assoc 2 4,Nat.mul_add,Nat.mul_add,assoc (2*4) 32,assoc (2*4) 8]
  rw [Nat.add_right_comm _ 8 (23*g),Nat.add_right_comm _ (60*m-22*h) (23*g),
    Nat.add_right_comm _ (8*d) (23*g)]
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right ?_ _) ?_) 8
  · have q := Nat.mul_le_mul_left 4 hk
    rw [assoc] at q
    have t := Nat.add_le_add_right (Nat.add_le_add_left q (169*g)) (23*g)
    rw [← sumMul,← sumMul] at t
    exact t
  · exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right m (by decide))

end Paired
#print axioms Paired.correct
#print axioms Paired.projected
#print axioms Paired.directBound
