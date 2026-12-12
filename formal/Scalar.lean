import Slope

/-!
# Finite scalar programs

An instruction interpreter for MODEL.md, with a simulation into Ram.Machine.
Words including work addresses have exactly the declared finite width.
Definitions such as width and eval describe the instruction set mathematically.
No program can call them as subroutines for the cost of one instruction.
-/

namespace Scalar

inductive Arg (R : Nat) where
  | reg (i : Fin R)
  | imm (v : Nat)

inductive Dest (R P : Nat) where
  | label (i : Fin P)
  | indirect (r : Fin R)

inductive Op where
  | copy | add | sub | lt | le | eq | cmp
  | bits (f : Bool → Bool → Bool)
  | shl | shr

inductive Instr (R P : Nat) where
  | read (dst addr : Fin R)
  | load (dst addr : Fin R)
  | store (addr src : Fin R)
  | alu (dst : Fin R) (op : Op) (a b : Arg R)
  | branch (src : Fin R) (whenZero : Bool) (target : Dest R P)
  | jump (target : Dest R P)
  | out (v : Arg R)
  | halt

/-- A fixed table of P instructions, and R registers. No dependence on n. -/
structure Program (R P : Nat) where
  lengthReg : Fin R
  code : Fin P → Instr R P

/-- Mathematical definition of the least adequate width by bounded search. -/
def seek (t : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f+1, k => if t ≤ 2^k then k else seek t f (k+1)

def required (n : Nat) := 256 * (n+2)
def width (n : Nat) := seek (required n) (required n) 0
@[irreducible] def limit (n : Nat) := 2 ^ width n

private theorem seekEnough (t f k : Nat) (bound : t ≤ k+f) :
    t ≤ 2 ^ seek t f k := by
  induction f generalizing k with
  | zero => exact Nat.le_trans bound (Nat.le_of_lt Nat.lt_two_pow_self)
  | succ f ih =>
    rw [seek]
    by_cases h : t ≤ 2^k
    · rw [ite_eq_left h]
      exact h
    · rw [ite_eq_right h]
      apply ih
      rw [Nat.add_right_comm]
      exact bound

private theorem seekLeast (t f k u : Nat) (ok : t ≤ 2^u) (le : k ≤ u) :
    seek t f k ≤ u := by
  induction f generalizing k with
  | zero => exact le
  | succ f ih =>
    rw [seek]
    by_cases h : t ≤ 2^k
    · rw [ite_eq_left h]
      exact le
    · rw [ite_eq_right h]
      apply ih
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst k
        exact (h ok).elim
      · exact lt

theorem widthExact (n : Nat) :
    required n ≤ limit n ∧ ∀ k, required n ≤ 2^k → width n ≤ k :=
  by unfold limit; exact ⟨seekEnough _ _ _ (Nat.le_add_left _ _),fun k h => seekLeast _ _ _ k h (Nat.zero_le _)⟩

theorem lengthFits (n : Nat) : n < limit n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)) (widthExact n).1)

theorem byteFits (n : Nat) {b : Nat} (h : b < 256) : b < limit n :=
  Nat.lt_of_lt_of_le h
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (widthExact n).1)

abbrev Word (n : Nat) := Fin (limit n)

def word (n v : Nat) : Word n :=
  ⟨v % limit n, Nat.mod_lt _ (by unfold limit; exact Nat.pow_pos (by decide : 0 < 2))⟩

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Apply one fixed binary truth table to corresponding pairs of bits. -/
def bitPairs (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w+1, a, b =>
    bit (f (decide (a%2 = 1)) (decide (b%2 = 1))) + 2 * bitPairs f w (a/2) (b/2)

variable {R P n : Nat}

/-- Unsigned order. cmp uses all-ones, zero, one for less, equal, greater.
An out-of-range shift faults. -/
def eval (op : Op) (a b : Word n) : Option (Word n) :=
  let x := a.val
  let y := b.val
  match op with
  | .copy => some a
  | .add => some (word n (x+y))
  | .sub => some (word n (limit n+x-y))
  | .lt => some (word n (bit (decide (x < y))))
  | .le => some (word n (bit (decide (x ≤ y))))
  | .eq => some (word n (bit (decide (x = y))))
  | .cmp => some (word n (if x < y then limit n - 1 else bit (decide (y < x))))
  | .bits f => some (word n (bitPairs f (width n) x y))
  | .shl => if y < width n then some (word n (Nat.shiftLeft x y)) else none
  | .shr => if y < width n then some (word n (Nat.shiftRight x y)) else none

/-- pc = P is the end marker. Work cells start uninitialized. -/
structure State (R P : Nat) where
  len : Nat
  pc : Fin (P+1)
  regs : Fin R → Word len
  work : Word len → Option (Word len)
  out : Option Bool

def boot (p : Program R P) (n : Nat) : State R P where
  len := n
  pc := ⟨0,Nat.succ_pos _⟩
  regs i := if i.val = p.lengthReg.val then ⟨n,lengthFits n⟩ else ⟨0,byteFits _ (by decide)⟩
  work _ := none
  out := none

def operand (s : State R P) : Arg R → Word s.len
  | .reg i => s.regs i
  | .imm v => word s.len v

/-- A decoded instruction with its sources already evaluated. A read is
pending until the interpreter supplies the externally visible byte. -/
inductive Effect (s : State R P) where
  | read (dst addr : Fin R) (next : s.pc.val < P)
  | assign (dst : Fin R) (v : Word s.len) (next : s.pc.val < P)
  | store (addr v : Word s.len) (next : s.pc.val < P)
  | emit (v : Bool) (next : s.pc.val < P)
  | transfer (pc : Fin (P+1))
  | halt (v : Bool)
  | fault

def fall (s : State R P) (next : s.pc.val < P) : Fin (P+1) :=
  ⟨s.pc.val + 1, Nat.succ_lt_succ next⟩

def transfer (s : State R P) : Dest R P → Effect s
  | .label i => .transfer ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  | .indirect r =>
    if h : (s.regs r).val < P then
      .transfer ⟨(s.regs r).val,Nat.lt_succ_of_lt h⟩
    else .fault

/-- A branch is charged even when it falls through. Output and halt are
separate instructions. A successful halt must follow exactly one bit output. -/
def decode (p : Program R P) (s : State R P) : Effect s :=
  if next : s.pc.val < P then
    match p.code ⟨s.pc.val,next⟩ with
    | .read dst addr =>
      if (s.regs addr).val < s.len then .read dst addr next else .fault
    | .load dst addr =>
      match s.work (s.regs addr) with
      | some v => .assign dst v next
      | none => .fault
    | .store addr src => .store (s.regs addr) (s.regs src) next
    | .alu dst op a b =>
      match eval op (operand s a) (operand s b) with
      | some v => .assign dst v next
      | none => .fault
    | .branch src whenZero target =>
      if decide ((s.regs src).val = 0) = whenZero
        then transfer s target else .transfer (fall s next)
    | .jump target => transfer s target
    | .out v =>
      match s.out with
      | some _ => .fault
      | none =>
        if (operand s v).val = 0 then .emit false next
        else if (operand s v).val = 1 then .emit true next
        else .fault
    | .halt =>
      match s.out with
      | some b => .halt b
      | none => .fault
  else .fault

def assign (s : State R P) (dst : Fin R) (v : Word s.len)
    (next : s.pc.val < P) : State R P :=
  {s with pc := fall s next, regs := fun i => if i.val = dst.val then v else s.regs i}

/-- On every actual byte the new register contains that byte, by byteFits.
The other case just completes the transition for arbitrary natural inputs. -/
def readByte (s : State R P) (dst : Fin R) (next : s.pc.val < P) (b : Nat) : State R P :=
  if h : b < limit s.len then assign s dst ⟨b,h⟩ next else {s with pc := fall s next}

def storeWord (s : State R P) (addr v : Word s.len) (next : s.pc.val < P) : State R P :=
  {s with pc := fall s next, work := fun i => if i.val = addr.val then some v else s.work i}

def emit (s : State R P) (v : Bool) (next : s.pc.val < P) : State R P :=
  {s with pc := fall s next, out := some v}

/-- Direct instruction-counted interpreter. none signals a fault or timeout. -/
def run (p : Program R P) (x : List Nat) : Nat → State R P → Option Bool
  | 0, _ => none
  | f+1, s =>
    match decode p s with
    | .read dst addr next =>
      run p x f (readByte s dst next (Ram.byteAt x (s.regs addr).val))
    | .assign dst v next => run p x f (assign s dst v next)
    | .store addr v next => run p x f (storeWord s addr v next)
    | .emit v next => run p x f (emit s v next)
    | .transfer pc => run p x f {s with pc := pc}
    | .halt b => some b
    | .fault => none

def decideBytes (p : Program R P) (x : List Nat) (budget : Nat) : Option Bool :=
  run p x budget (boot p x.length)

/- Enumerating the register values is proof instrumentation, never an
instruction available to a program. -/
private def enumerate : (k : Nat) → (Fin k → Nat) → List Nat
  | 0, _ => []
  | k+1, f => f ⟨0,Nat.succ_pos _⟩ :: enumerate k (fun i => f i.succ)

private theorem enumSize (k : Nat) (f : Fin k → Nat) : (enumerate k f).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (fun i => f i.succ))

private theorem enumContains (k : Nat) (f : Fin k → Nat) (i : Fin k) :
    f i ∈ enumerate k f := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ i.isLt).elim
  | succ k ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact List.mem_cons_self
    | succ i =>
      exact List.mem_cons_of_mem _ (ih (fun j => f j.succ) ⟨i,Nat.lt_of_succ_lt_succ hi⟩)

private theorem enumOrigin (k : Nat) (f : Fin k → Nat) (v : Nat) (h : v ∈ enumerate k f) :
    ∃ i, v = f i := by
  induction k with
  | zero => cases h
  | succ k ih =>
    rw [enumerate] at h
    cases h with
    | head => exact ⟨⟨0,Nat.succ_pos _⟩,rfl⟩
    | tail _ ht =>
      obtain ⟨i,eq⟩ := ih (fun j => f j.succ) ht
      exact ⟨i.succ,eq⟩

def ip (s : State R P) : Nat := s.pc.val
def regList (s : State R P) := enumerate R (fun i => (s.regs i).val)

theorem regMem (s : State R P) (i : Fin R) : (s.regs i).val ∈ regList s :=
  enumContains R (fun j => (s.regs j).val) i

/-- Every initial register contains only zero or the input length. -/
theorem bootOrigin (p : Program R P) (n i : Nat) (h : i ∈ regList (boot p n)) :
    i = 0 ∨ i = n := by
  obtain ⟨j,e⟩ := enumOrigin R _ i h
  change i = ((boot p n).regs j).val at e
  unfold boot at e
  dsimp only at e
  by_cases same : j.val = p.lengthReg.val
  · rw [ite_eq_left same] at e
    exact .inr e
  · rw [ite_eq_right same] at e
    exact .inl e

theorem assignFresh (s : State R P) (dst : Fin R) (v : Word s.len)
    (next : s.pc.val < P) (j : Nat) (h : j ∈ regList (assign s dst v next)) :
    j ∈ regList s ∨ j = v.val := by
  obtain ⟨i,eq⟩ := enumOrigin R _ j h
  change j = (if i.val = dst.val then v else s.regs i).val at eq
  by_cases same : i.val = dst.val
  · rw [ite_eq_left same] at eq
    exact .inr eq
  · rw [ite_eq_right same] at eq
    exact .inl (eq.symm ▸ regMem s i)

theorem readAdvance (s : State R P) (dst : Fin R) (next : s.pc.val < P)
    (b : Nat) : ip (readByte s dst next b) = ip s + 1 := by
  unfold readByte
  by_cases h : b < limit s.len
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]; rfl

theorem readFresh (s : State R P) (dst : Fin R) (next : s.pc.val < P)
    (b j : Nat) (h : j ∈ regList (readByte s dst next b)) : j ∈ regList s ∨ j = b := by
  unfold readByte at h
  by_cases hb : b < limit s.len
  · rw [dite_eq_left hb] at h
    exact assignFresh _ _ _ _ _ h
  · rw [dite_eq_right hb] at h
    exact .inl h

/-- Mapping from actual steps to enlarged operations. Store and emit are
charged as local operations with an unused putative result. A failed
execution cannot satisfy the premise of simulate. -/
def action (p : Program R P) (s : State R P) : Ram.Action (State R P) ip regList s :=
  match decode p s with
  | .read dst addr next =>
    .read (s.regs addr).val (regMem s addr) (readByte s dst next)
      (readAdvance s dst next) (readFresh s dst next)
  | .assign dst v next =>
    .localOp v.val (assign s dst v next) rfl (assignFresh s dst v next)
  | .store addr v next =>
    .localOp 0 (storeWord s addr v next) rfl (fun _ h => .inl h)
  | .emit v next => .localOp 0 (emit s v next) rfl (fun _ h => .inl h)
  | .transfer pc => .jump {s with pc := pc} (fun _ h => h)
  | .halt b => .stop b
  | .fault => .stop false

def machine (p : Program R P) : Ram.Machine R P where
  State := State R P
  boot := boot p
  pc := ip
  regs := regList
  initial _ := Nat.le_of_eq (enumSize _ _)
  bounded s := Nat.le_of_lt_succ s.pc.isLt
  act := action p

private def returned (b : Bool) (o : Option Ram.Trace) : Prop :=
  ∃ t, o = some t ∧ t.answer = b

/-- Every successful execution of the direct interpreter induces a trace
of the relaxed machine returning exactly the same decision bit. -/
theorem simulate (p : Program R P) (x : List Nat) (fuel : Nat) (s : State R P)
    (b : Bool) (ok : run p x fuel s = some b) :
    ∃ t, Ram.execute (machine p) x (fuel+1) s = some t ∧ t.answer = b := by
  induction fuel generalizing s with
  | zero => cases ok
  | succ f ih =>
    rw [run] at ok
    have cmd : (machine p).act s = action p s := rfl
    change returned b (Ram.execute (machine p) x (f+1+1) s)
    rw [Ram.execute.eq_2 (machine p) x s (f+1),cmd,action]
    cases op : decode p s with
    | read dst addr next =>
      rw [op] at ok
      dsimp only at ok ⊢
      obtain ⟨t,ht,hb⟩ := ih _ ok
      refine ⟨t.read (s.regs addr).val,?_,hb⟩
      rw [ht]
      rfl
    | assign dst v next =>
      rw [op] at ok
      dsimp only at ok ⊢
      obtain ⟨t,ht,hb⟩ := ih _ ok
      refine ⟨t.write v.val,?_,hb⟩
      rw [ht]
      rfl
    | store addr v next =>
      rw [op] at ok
      dsimp only at ok ⊢
      obtain ⟨t,ht,hb⟩ := ih _ ok
      refine ⟨t.write 0,?_,hb⟩
      rw [ht]
      rfl
    | emit v next =>
      rw [op] at ok
      dsimp only at ok ⊢
      obtain ⟨t,ht,hb⟩ := ih _ ok
      refine ⟨t.write 0,?_,hb⟩
      rw [ht]
      rfl
    | transfer pc =>
      rw [op] at ok
      dsimp only at ok ⊢
      obtain ⟨t,ht,hb⟩ := ih _ ok
      refine ⟨t.jump,?_,hb⟩
      rw [ht]
      rfl
    | halt v =>
      rw [op] at ok
      dsimp only at ok ⊢
      exact ⟨⟨[],[],0,v⟩,rfl,Option.some.inj ok⟩
    | fault =>
      rw [op] at ok
      cases ok

def CorrectIn (p : Program R P) (valid sat : List Nat → Prop) (budget : Nat → Nat) : Prop :=
  ∀ x, valid x → ∃ b, decideBytes p x (budget x.length) = some b ∧ (b = true ↔ sat x)

theorem liftBound {p : Program R P} {valid sat : List Nat → Prop} {budget : Nat → Nat}
    (good : CorrectIn p valid sat budget) : Ram.SolvesIn (machine p) valid sat budget := by
  intro x hx
  obtain ⟨b,ok,hb⟩ := good x hx
  obtain ⟨t,ht,answer⟩ := simulate p x _ _ _ ok
  exact ⟨t,ht,answer.symm ▸ hb⟩

/-- No correct scalar program can achieve the coefficient two with any
finite additive constant, even when the promise specifies only the fragment. -/
theorem beatsDouble {p : Program R P} {valid sat : List Nat → Prop} {budget : Nat → Nat}
    (agreement : DigitSAT.AgreesOnFragment valid sat)
    (good : CorrectIn p valid sat budget) (b N : Nat) :
    ∃ n, N ≤ n ∧ 2*n+b < budget n :=
  DigitSAT.beatsDouble agreement (liftBound good) b N

def Meets (p : Program R P) (x : List Nat) (cnf : PrefixSAT.CNF) : Prop :=
  ∃ b, decideBytes p x (2*x.length+10) = some b ∧ (b = true ↔ PrefixSAT.Satisfiable cnf)

/-- Direct rejection on explicitly serialized CNFs. No assumption on a
parser, a particular algorithm, success on malformed inputs, or workspace. -/
theorem impossible (p : Program R P) :
    ¬ (∀ v a xs, DigitSAT.numeral v → DigitSAT.permitted v a →
        (∀ t ∈ xs, DigitSAT.permitted v t) →
        Meets p (DigitSAT.encoded v a xs) (DigitSAT.formula a xs)) := by
  intro ok
  apply DigitSAT.impossible (machine p)
  intro v a xs hv ha hx
  obtain ⟨b,runOk,hb⟩ := ok v a xs hv ha hx
  obtain ⟨t,ht,answer⟩ := simulate p _ _ _ _ runOk
  exact ⟨t,ht,answer.symm ▸ hb⟩

end Scalar

#print axioms Scalar.widthExact
#print axioms Scalar.simulate
#print axioms Scalar.beatsDouble
#print axioms Scalar.impossible
