import Byte

/-!
# A scalar RAM obstruction

Overapproximation of MODEL.md for a lower bound. A deterministic controller
may inspect all of its internal state. Data are arbitrary natural numbers.
Between jumps the instruction pointer advances by one, never wrapping. A read
must name an address already in a register. Only a byte can be new in the
registers after that read. A local instruction can introduce at most one new
register value. Jumps cannot create register values. The final decision is
free. These relaxations grant power to the machine, not to the lower bound.
-/

namespace Ram

inductive Action (σ : Type) (pc : σ → Nat) (regs : σ → List Nat) (s : σ) where
  | read (addr : Nat) (ready : addr ∈ regs s) (next : Nat → σ)
      (advance : ∀ b, pc (next b) = pc s + 1)
      (fresh : ∀ b i, i ∈ regs (next b) → i ∈ regs s ∨ i = b)
  | localOp (value : Nat) (next : σ)
      (advance : pc next = pc s + 1)
      (fresh : ∀ i, i ∈ regs next → i ∈ regs s ∨ i = value)
  | jump (next : σ) (preserve : ∀ i, i ∈ regs next → i ∈ regs s)
  | stop (answer : Bool)

/-- At most R initial register values. Program counters are in [0,P],
with P allowed as an end marker. All future state changes use act. -/
structure Machine (R P : Nat) where
  State : Type
  boot : Nat → State
  pc : State → Nat
  regs : State → List Nat
  initial : ∀ n, (regs (boot n)).length ≤ R
  bounded : ∀ s, pc s ≤ P
  act : ∀ s, Action State pc regs s

/-- Analytical log only. Recording this log is not part of the machine. -/
structure Trace where
  queries : List Nat
  writes : List Nat
  jumps : Nat
  answer : Bool

def Trace.read (i : Nat) (t : Trace) : Trace := {t with queries := i :: t.queries}
def Trace.write (v : Nat) (t : Trace) : Trace := {t with writes := v :: t.writes}
def Trace.jump (t : Trace) : Trace := {t with jumps := t.jumps + 1}
def Trace.straight (t : Trace) : Nat := t.queries.length + t.writes.length
def Trace.cost (t : Trace) : Nat := t.straight + t.jumps

variable {R P : Nat}

/-- The last unit of fuel permits a free stop. Input is visible only to read. -/
def execute (m : Machine R P) (x : List Nat) : Nat → m.State → Option Trace
  | 0, _ => none
  | f+1, s =>
    match m.act s with
    | .read i _ next _ _ =>
      (execute m x f (next (byteAt x i))).map (Trace.read i)
    | .localOp v next _ _ => (execute m x f next).map (Trace.write v)
    | .jump next _ => (execute m x f next).map Trace.jump
    | .stop b => some ⟨[], [], 0, b⟩

/-- A uniform worst-case bound on an arbitrary decision language with a promise. -/
def SolvesIn (m : Machine R P) (valid sat : List Nat → Prop) (budget : Nat → Nat) : Prop :=
  ∀ x, valid x → ∃ t, execute m x (budget x.length + 1) (m.boot x.length) = some t ∧
    (t.answer = true ↔ sat x)

/-- The particular cap under investigation. -/
def Solves (m : Machine R P) (valid sat : List Nat → Prop) : Prop :=
  SolvesIn m valid sat (fun n => 2*n+10)

private theorem unmap {z : Option Trace} {t : Trace} {f : Trace → Trace}
    (h : z.map f = some t) : ∃ u, z = some u ∧ t = f u := by
  cases z with
  | none => cases h
  | some u =>
    cases h
    exact ⟨u,rfl,rfl⟩

/-- Deterministic replay. Only the addresses actually probed need agree. -/
theorem replay (m : Machine R P) (x y : List Nat) (fuel : Nat) (s : m.State)
    (t : Trace) (run : execute m x fuel s = some t)
    (agree : ∀ i ∈ t.queries, byteAt y i = byteAt x i) :
    execute m y fuel s = some t := by
  induction fuel generalizing s t with
  | zero => cases run
  | succ f ih =>
    rw [execute] at run ⊢
    cases op : m.act s with
    | stop b =>
      rw [op] at run
      exact run
    | read i ready next advance fresh =>
      rw [op] at run
      dsimp only at run ⊢
      obtain ⟨u,hu,rfl⟩ := unmap run
      rw [agree i List.mem_cons_self,
        ih _ u hu (fun j hj => agree j (List.mem_cons_of_mem i hj))]
      rfl
    | localOp v next advance fresh =>
      rw [op] at run
      dsimp only at run ⊢
      obtain ⟨u,hu,rfl⟩ := unmap run
      rw [ih _ u hu agree]
      rfl
    | jump next preserve =>
      rw [op] at run
      dsimp only at run ⊢
      obtain ⟨u,hu,rfl⟩ := unmap run
      rw [ih _ u hu agree]
      rfl

private theorem cons_cases {i a : Nat} {l : List Nat} (h : i ∈ a :: l) :
    i = a ∨ i ∈ l := by
  cases h with
  | head => exact .inl rfl
  | tail _ ht => exact .inr ht

private theorem mem_cases (i : Nat) (l : List Nat) : i ∈ l ∨ i ∉ l := by
  induction l with
  | nil => exact .inr (fun h => by cases h)
  | cons a l ih =>
    cases Nat.decEq i a with
    | isTrue e =>
      subst i
      exact .inl List.mem_cons_self
    | isFalse ne =>
      rcases ih with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr (fun ha => (cons_cases ha).elim ne h)

/-- In any correct bounded execution, each sensitive position occurs. -/
theorem sensitiveIn (m : Machine R P) {valid sat : List Nat → Prop}
    {budget : Nat → Nat} (ok : SolvesIn m valid sat budget) {x : List Nat} {t : Trace}
    (run : execute m x (budget x.length + 1) (m.boot x.length) = some t)
    (correct : t.answer = true ↔ sat x) {i : Nat} (flip : Flip valid sat x i) :
    i ∈ t.queries := by
  rcases mem_cases i t.queries with found | missing
  · exact found
  · obtain ⟨y,hy,len,same,different⟩ := flip
    have run' := replay m x y _ _ t run
      (fun j hj => same j (fun eq => missing (eq ▸ hj)))
    obtain ⟨u,hu,cu⟩ := ok y hy
    rw [len] at hu
    have eq := Option.some.inj (hu.symm.trans run')
    subst u
    have bad : sat x ↔ ¬ sat x := correct.symm.trans (cu.trans different)
    have no : ¬ sat x := fun h => bad.mp h h
    exact (no (bad.mpr no)).elim

theorem sensitive (m : Machine R P) {valid sat : List Nat → Prop}
    (ok : Solves m valid sat) {x : List Nat} {t : Trace}
    (run : execute m x (2*x.length+10+1) (m.boot x.length) = some t)
    (correct : t.answer = true ↔ sat x) {i : Nat} (flip : Flip valid sat x i) :
    i ∈ t.queries := by
  exact sensitiveIn m ok run correct flip

/-- Global bounds extracted from individual instructions. The second inequality
counts straight-line work between control transfers, including the opening and
closing segments. The membership property accounts for all address sources. -/
structure Accounting (m : Machine R P) (fuel : Nat) (s : m.State) (t : Trace) : Prop where
  cost : t.cost < fuel
  blocks : t.straight + m.pc s ≤ (t.jumps + 1) * P
  sources : ∀ i ∈ t.queries, i < 256 ∨ i ∈ m.regs s ∨ i ∈ t.writes

private theorem next_cost {t u : Trace} {f : Nat} (hs : t.straight = u.straight + 1)
    (hj : t.jumps = u.jumps) (h : u.cost < f) : t.cost < f+1 := by
  unfold Trace.cost
  rw [hs,hj,Nat.add_right_comm]
  exact Nat.succ_lt_succ h

private theorem next_blocks {t u : Trace} {a b : Nat} (hs : t.straight = u.straight + 1)
    (hj : t.jumps = u.jumps) (ha : b = a + 1)
    (h : u.straight + b ≤ (u.jumps+1)*P) : t.straight + a ≤ (t.jumps+1)*P := by
  rw [hs,hj,Nat.add_right_comm,Nat.add_assoc,← ha]
  exact h

theorem account (m : Machine R P) (x : List Nat) (small : ∀ i, byteAt x i < 256)
    (fuel : Nat) (s : m.State) (t : Trace) (run : execute m x fuel s = some t) :
    Accounting m fuel s t := by
  induction fuel generalizing s t with
  | zero => cases run
  | succ f ih =>
    rw [execute] at run
    cases op : m.act s with
    | stop b =>
      rw [op] at run
      cases run
      refine ⟨Nat.succ_pos _,?_,fun i h => by cases h⟩
      change 0 + m.pc s ≤ 1 * P
      rw [Nat.zero_add,Nat.one_mul]
      exact m.bounded s
    | read i ready next advance fresh =>
      rw [op] at run
      dsimp only at run
      obtain ⟨u,hu,rfl⟩ := unmap run
      have a := ih _ _ hu
      have hs : (u.read i).straight = u.straight + 1 :=
        Nat.succ_add u.queries.length u.writes.length
      refine ⟨next_cost hs rfl a.cost, next_blocks hs rfl (advance _) a.blocks, ?_⟩
      intro j hj
      rcases cons_cases hj with e | h
      · subst j
        exact .inr (.inl ready)
      · rcases a.sources j h with low | reg | written
        · exact .inl low
        · rcases fresh _ _ reg with old | new
          · exact .inr (.inl old)
          · exact .inl (new.symm ▸ small i)
        · exact .inr (.inr written)
    | localOp v next advance fresh =>
      rw [op] at run
      dsimp only at run
      obtain ⟨u,hu,rfl⟩ := unmap run
      have a := ih _ _ hu
      have hs : (u.write v).straight = u.straight + 1 := rfl
      refine ⟨next_cost hs rfl a.cost, next_blocks hs rfl advance a.blocks, ?_⟩
      intro j hj
      rcases a.sources j hj with low | reg | written
      · exact .inl low
      · rcases fresh _ reg with old | new
        · exact .inr (.inl old)
        · subst j
          exact .inr (.inr List.mem_cons_self)
      · exact .inr (.inr (List.mem_cons_of_mem _ written))
    | jump next preserve =>
      rw [op] at run
      dsimp only at run
      obtain ⟨u,hu,rfl⟩ := unmap run
      have a := ih _ _ hu
      refine ⟨Nat.succ_lt_succ a.cost, ?_, ?_⟩
      · have h := Nat.le_trans (Nat.le_add_right _ _) a.blocks
        change u.straight + m.pc s ≤ (u.jumps + 1 + 1)*P
        rw [Nat.succ_mul]
        exact Nat.add_le_add h (m.bounded s)
      · intro j hj
        rcases a.sources j hj with low | reg | written
        · exact .inl low
        · exact .inr (.inl (preserve j reg))
        · exact .inr (.inr written)

/- A constructive cardinality proof. Using explicit witnesses for deletion
avoids stronger dependencies of the generic library subset theorem. -/
private theorem delete_one {x : Nat} {xs : List Nat} (hit : x ∈ xs) :
    ∃ ys : List Nat, ys.length + 1 = xs.length ∧
      ∀ y, x ≠ y → y ∈ xs → y ∈ ys := by
  induction hit with
  | @head l =>
    exact ⟨l, rfl, fun _ ne h => (cons_cases h).resolve_left (fun e => ne e.symm)⟩
  | @tail a l hit ih =>
    obtain ⟨ys,len,keep⟩ := ih
    refine ⟨a :: ys,congrArg Nat.succ len,?_⟩
    intro y ne h
    rcases cons_cases h with e | h'
    · subst y
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (keep y ne h')

private theorem enough_space {s t : List Nat} (nd : s.Nodup)
    (covered : ∀ i ∈ s, i ∈ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    cases nd with
    | cons ne tail =>
      obtain ⟨u,len,keep⟩ := delete_one (covered a List.mem_cons_self)
      rw [← len]
      exact Nat.succ_le_succ (ih tail
        (fun i hi => keep i (ne i hi) (covered i (List.mem_cons_of_mem a hi))))

private def below : Nat → List Nat
  | 0 => []
  | n+1 => n :: below n

private theorem below_mem {i n : Nat} (h : i < n) : i ∈ below n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | lt
    · subst i
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem n (ih lt)

private theorem below_len (n : Nat) : (below n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem app_len (l r : List Nat) : (l ++ r).length = l.length + r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    rw [List.cons_append, List.length_cons, List.length_cons, ih, Nat.succ_add]

/-- Queried positions require reads and, apart from initially available
numbers and possible byte values, also separate address producers. -/
theorem two_charges (m : Machine R P) {n fuel : Nat} {t : Trace}
    (a : Accounting m fuel (m.boot n) t) {S : List Nat}
    (nd : S.Nodup) (hit : ∀ i ∈ S, i ∈ t.queries) :
    2*S.length ≤ t.straight + (R+256) := by
  have reads := enough_space nd hit
  have covered : ∀ i ∈ S, i ∈ t.writes ++ (m.regs (m.boot n) ++ below 256) := by
    intro i hi
    rcases a.sources i (hit i hi) with low | reg | written
    · exact List.mem_append_right _ (List.mem_append_right _ (below_mem low))
    · exact List.mem_append_right _ (List.mem_append_left _ reg)
    · exact List.mem_append_left _ written
  have count := enough_space nd covered
  rw [app_len, app_len, below_len] at count
  have writers : S.length ≤ t.writes.length + (R+256) :=
    Nat.le_trans count (Nat.add_le_add_left (Nat.add_le_add_right (m.initial n) _) _)
  rw [Nat.two_mul, Trace.straight, Nat.add_assoc]
  exact Nat.add_le_add reads writers

private theorem distribute (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

/-- Finite straight-line code forces extra control transfers. Division-free
so the statement covers every P, including P = 0. -/
theorem control {m : Machine R P} {fuel : Nat} {s : m.State} {t : Trace}
    (a : Accounting m fuel s t) : t.straight*(P+1) ≤ (t.cost+1)*P := by
  have bound := Nat.le_trans (Nat.le_add_right _ _) a.blocks
  rw [Nat.mul_succ, Trace.cost, Nat.add_assoc, distribute]
  exact Nat.add_le_add_left bound _

/-- A necessary inequality on every collection of distinct sensitive addresses.
It applies to decision languages on bytes, without assumptions on the source
of their sensitivity or on the complexity of any individual local operation. -/
theorem obstructionIn {R P : Nat} (m : Machine R P) {valid sat : List Nat → Prop}
    {budget : Nat → Nat} (ok : SolvesIn m valid sat budget) (x : List Nat) (hx : valid x)
    (small : ∀ i, byteAt x i < 256) (S : List Nat) (nd : S.Nodup)
    (sens : ∀ i ∈ S, Flip valid sat x i) :
    2*S.length*(P+1) ≤ (budget x.length + 1)*P + (R+256)*(P+1) := by
  obtain ⟨t,run,correct⟩ := ok x hx
  have a := account m x small _ _ t run
  have charges := two_charges m a nd (fun i hi => sensitiveIn m ok run correct (sens i hi))
  have h := Nat.mul_le_mul_right (P+1) charges
  rw [distribute] at h
  have time : t.cost+1 ≤ budget x.length + 1 := a.cost
  exact Nat.le_trans h
    (Nat.add_le_add_right (Nat.le_trans (control a) (Nat.mul_le_mul_right P time)) _)

/-- Specialization to the requested time bound. -/
theorem obstruction {R P : Nat} (m : Machine R P) {valid sat : List Nat → Prop}
    (ok : Solves m valid sat) (x : List Nat) (hx : valid x)
    (small : ∀ i, byteAt x i < 256) (S : List Nat) (nd : S.Nodup)
    (sens : ∀ i ∈ S, Flip valid sat x i) :
    2*S.length*(P+1) ≤ ((2*x.length+10)+1)*P + (R+256)*(P+1) := by
  exact obstructionIn m ok x hx small S nd sens

end Ram

#print axioms Ram.replay
#print axioms Ram.sensitive
#print axioms Ram.account
#print axioms Ram.two_charges
#print axioms Ram.control
#print axioms Ram.obstructionIn
#print axioms Ram.obstruction
