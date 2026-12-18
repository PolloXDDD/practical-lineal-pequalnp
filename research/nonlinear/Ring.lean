import Init

/-! Exact gate signs, a telescoping ring, and local projection identities. -/
namespace GuardedRing

def add (a b : Bool) := xor a b

def group (x z t p q c r u : Bool) : Bool :=
  let a := if add (add c r) u then x else !x
  let b := if r then !z else z
  let d := if u then !t else t
  (a || b || d || p) && (a || b || d || q) && (!a || b || d || !p || !q)

def gate (x z t p q c : Bool) : Bool :=
  group x z t p q c false false && group x z t p q c false true &&
  group x z t p q c true false && group x z t p q c true true

theorem gateLaw (x z t p q c : Bool) :
    gate x z t p q c = true ↔ add x z = add (add t (p && q)) c := by
  cases x <;> cases z <;> cases t <;> cases p <;> cases q <;> cases c <;> decide

def total : List Bool → Bool
  | [] => false
  | b :: rest => add b (total rest)

def path : List Bool → Bool → Bool → Prop
  | [], x, z => x = z
  | b :: rest, x, z => ∃ next, add x next = b ∧ path rest next z

theorem compose (x y z b c : Bool) (h : add x y = b) (k : add y z = c) :
    add x z = add b c := by
  rw [← h, ← k]
  cases x <;> cases y <;> cases z <;> rfl

theorem split (x z b c : Bool) (h : add x z = add b c) :
    add x (add x b) = b ∧ add (add x b) z = c := by
  cases x <;> cases z <;> cases b <;> cases c <;> first
    | exact ⟨rfl,rfl⟩
    | cases h

theorem pathLaw (rows : List Bool) (x z : Bool) :
    path rows x z ↔ add x z = total rows := by
  induction rows generalizing x with
  | nil =>
    change x = z ↔ add x z = false
    cases x <;> cases z <;> decide
  | cons b rest ih =>
    constructor
    · rintro ⟨next,h,k⟩
      exact compose x next z b _ h ((ih next).mp k)
    · intro h
      have e := split x z b (total rest) h
      exact ⟨_,e.1,(ih _).mpr e.2⟩

theorem ringLaw (rows : List Bool) : (∃ x, path rows x x) ↔ total rows = false := by
  constructor
  · rintro ⟨x,h⟩
    have k := (pathLaw _ _ _).mp h
    exact k.symm.trans (by cases x <;> rfl)
  · intro h
    exact ⟨false,(pathLaw _ _ _).mpr h.symm⟩

def Independent (f : Bool → Bool → Bool) : Prop :=
  ∀ a b, f a b = true → f (!a) b = false ∧ f a (!b) = false

def offset (f : Bool → Bool → Bool) := f false true || f true false

theorem squareLaw (f : Bool → Bool → Bool) (h : Independent f)
    (a b : Bool) (e : f a b = true) : b = add a (offset f) := by
  unfold offset
  cases a <;> cases b
  · have l : f false true = false := (h false false e).2
    have r : f true false = false := (h false false e).1
    rw [l,r]
    rfl
  · rw [e]
    rfl
  · rw [e]
    cases f false true <;> rfl
  · have l : f false true = false := (h true true e).1
    have r : f true false = false := (h true true e).2
    rw [l,r]
    rfl

theorem lightLaw (f : Bool → Bool → Bool → Bool) (h : ∀ s, Independent (f s))
    (s a b : Bool) (e : f s a b = true) :
    b = add (add a (offset (f false))) (s && add (offset (f false)) (offset (f true))) := by
  have k := squareLaw (f s) (h s) a b e
  rw [k]
  cases s <;> cases a <;> cases offset (f false) <;> cases offset (f true) <;> rfl

def wrong (f : Bool → Bool → Bool) (out a b t : Bool) : Bool :=
  (t == add a b) && (out != f a b)

theorem checksum (f : Bool → Bool → Bool) (out a b : Bool) :
    wrong f out a b (add a b) = false ↔ out = f a b := by
  unfold wrong
  cases out <;> cases f a b <;> cases add a b <;> decide

theorem localRepair (f : Bool → Bool → Bool) (out a b t : Bool)
    (e : wrong f out a b t = true) :
    wrong f (!out) a b t = false ∧ wrong f out (!a) b t = false ∧
    wrong f out a (!b) t = false ∧ wrong f out a b (!t) = false := by
  have k : t = add a b ∧ out = !(f a b) := by
    unfold wrong at e
    revert e
    cases t <;> cases add a b <;> cases out <;> cases f a b <;> decide
  rw [k.1,k.2]
  unfold wrong
  cases a <;> cases b <;> first
    | cases f false false <;> exact ⟨rfl,rfl,rfl,rfl⟩
    | cases f false true <;> exact ⟨rfl,rfl,rfl,rfl⟩
    | cases f true false <;> exact ⟨rfl,rfl,rfl,rfl⟩
    | cases f true true <;> exact ⟨rfl,rfl,rfl,rfl⟩

end GuardedRing
#print axioms GuardedRing.gateLaw
#print axioms GuardedRing.compose
#print axioms GuardedRing.split
#print axioms GuardedRing.pathLaw
#print axioms GuardedRing.ringLaw
#print axioms GuardedRing.squareLaw
#print axioms GuardedRing.lightLaw
#print axioms GuardedRing.checksum
#print axioms GuardedRing.localRepair
