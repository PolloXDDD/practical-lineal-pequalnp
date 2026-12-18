import Product

/-! An abstract support calculus after quotienting by positive rows.
A profile records how many variables a squarefree monomial uses per row.
The calculus deliberately permits arbitrary cancellation and arbitrary
outputs whenever a full row requires reduction. -/
namespace Transversal
namespace Profile

def degree : Row → Nat
  | [] => 0
  | x :: xs => x + degree xs

def hit : Row → Row → Prop
  | [], ms => ms = []
  | _ :: ws, ms => match ms with
    | [] => False
    | x :: xs => 1 ≤ x ∧ hit ws xs

def proper : Row → Row → Prop
  | [], ms => ms = []
  | w :: ws, ms => match ms with
    | [] => False
    | x :: xs => x < w ∧ proper ws xs

def atLeast (d : Nat) (ws : Row) := ∀ w ∈ ws, d ≤ w

theorem hitSize {ws ms : Row} (h : hit ws ms) : ws.length ≤ degree ms := by
  induction ws generalizing ms with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    cases ms with
    | nil => exact False.elim h
    | cons x xs =>
      rw [List.length_cons, Nat.add_comm,degree]
      exact Nat.add_le_add h.1 (ih h.2)

/-- Any hitting monomial with a full row has degree at least d + g - 1. -/
theorem lightProper {d : Nat} {ws ms : Row} (a : atLeast d ws)
    (h : hit ws ms) (s : degree ms + 1 < d + ws.length) : proper ws ms := by
  induction ws generalizing ms with
  | nil => exact h
  | cons w ws ih =>
    cases ms with
    | nil => exact False.elim h
    | cons x xs =>
      rw [degree,List.length_cons,Nat.add_succ] at s
      have k := Nat.lt_of_succ_lt_succ s
      constructor
      · exact Nat.lt_of_not_ge (fun ge => Nat.not_le_of_gt k
          (Nat.add_le_add (Nat.le_trans (a w List.mem_cons_self) ge) (hitSize h.2)))
      · have le : degree xs + 1 ≤ x + degree xs := by
          rw [Nat.add_comm]
          exact Nat.add_le_add_right h.1 _
        exact ih (fun _ e => a _ (List.mem_cons_of_mem _ e)) h.2 (Nat.lt_of_le_of_lt le k)

/-- Multiplication by one variable prior to normal form reduction. A repeated
factor may leave the squarefree support unchanged. -/
inductive Inc : Row → Row → Prop
  | same (xs : Row) : Inc xs xs
  | here (x : Nat) (xs : Row) : Inc (x :: xs) ((x+1) :: xs)
  | later (x : Nat) {xs ys : Row} (h : Inc xs ys) : Inc (x :: xs) (x :: ys)

theorem incDegree {ms ns : Row} (h : Inc ms ns) : degree ns ≤ degree ms + 1 := by
  induction h with
  | same _ => exact Nat.le_succ _
  | here x xs =>
    rw [degree,degree,Nat.succ_add]
    exact Nat.le_refl _
  | later x _ ih => exact Nat.add_le_add_left ih _

theorem incHit {ws ms ns : Row} (a : Inc ms ns) (h : hit ws ms) : hit ws ns := by
  induction a generalizing ws with
  | same _ => exact h
  | here x xs =>
    cases ws with
    | nil => exact False.elim (nomatch (show x :: xs = [] from h))
    | cons w ws => exact ⟨Nat.succ_le_succ (Nat.zero_le _),h.2⟩
  | @later x xs ys _ ih =>
    cases ws with
    | nil => exact False.elim (nomatch (show x :: xs = [] from h))
    | cons w ws => exact ⟨h.1,ih h.2⟩

/-- No restriction on a reduction if a full row is present. -/
def transition (ws ms ns : Row) := ∃ r, Inc ms r ∧ (proper ws r → r = ns)

theorem stable {ws ms ns : Row} {d cap : Nat} (a : atLeast d ws)
    (s : cap + 1 < d + ws.length) (h : hit ws ms)
    (l : degree ms < cap) (v : transition ws ms ns) : hit ws ns := by
  obtain ⟨r,i,k⟩ := v
  have hr := incHit i h
  have e := Nat.succ_le_succ (Nat.le_trans (incDegree i) l)
  exact k (lightProper a hr (Nat.lt_of_le_of_lt e s)) ▸ hr

abbrev Support := Row → Prop

/-- Profiles represent monomials with nonzero coefficients. The rule for
addition allows removal of any set of monomials. -/
inductive Proof (ws : Row) (cap : Nat) : Support → Prop where
  | input (p : Support) (h : ∀ ms, p ms → hit ws ms) : Proof ws cap p
  | add {p q r : Support} (hp : Proof ws cap p) (hq : Proof ws cap q)
      (h : ∀ ms, r ms → p ms ∨ q ms) : Proof ws cap r
  | multiply {p q : Support} (hp : Proof ws cap p)
      (light : ∀ ms, p ms → degree ms < cap)
      (h : ∀ ns, q ns → ∃ ms, p ms ∧ transition ws ms ns) : Proof ws cap q

theorem preserves {ws : Row} {p : Support} {d cap : Nat}
    (a : atLeast d ws) (s : cap + 1 < d + ws.length) (h : Proof ws cap p) :
    ∀ ms, p ms → hit ws ms := by
  induction h with
  | input _ k => exact k
  | add _ _ k ip iq => exact fun ms b => (k ms b).elim (ip _) (iq _)
  | multiply _ light k ip =>
    intro ns b
    obtain ⟨ms,hm,v⟩ := k _ b
    exact stable a s (ip _ hm) (light _ hm) v

def origin : Row → Row
  | [] => []
  | _ :: ws => 0 :: origin ws

theorem threshold {w d cap : Nat} {ws : Row} {p : Support}
    (a : atLeast d (w :: ws)) (s : cap < d + ws.length)
    (h : Proof (w :: ws) cap p) : ¬ p (origin (w :: ws)) := by
  intro b
  have c := preserves a (cap := cap) (Nat.succ_lt_succ s) h _ b
  exact Nat.not_succ_le_zero _ c.1

def sortedWidths : Row → Prop
  | [] => True
  | w :: ws => atLeast w ws ∧ sortedWidths ws

def larger (a b : Nat) := if a ≤ b then b else a

def cost : Row → Nat
  | [] => 0
  | w :: ws => larger (w + ws.length) (cost ws)

theorem costIff {w cap : Nat} {ws : Row} :
    cost (w :: ws) ≤ cap ↔ w + ws.length ≤ cap ∧ cost ws ≤ cap := by
  rw [cost,larger]
  by_cases h : w + ws.length ≤ cost ws
  · rw [ite_eq_left h]
    exact ⟨fun k => ⟨Nat.le_trans h k,k⟩,fun k => k.2⟩
  · rw [ite_eq_right h]
    exact ⟨fun k => ⟨k,Nat.le_trans (Nat.le_of_not_ge h) k⟩,fun k => k.1⟩

/-- Restricting the leading groups to one selection each is a separate
operation. This predicate requires the resulting profile derivations. -/
def refutesSuffixes (cap : Nat) : Row → Prop
  | [] => True
  | w :: ws =>
    (∃ p, Proof (w :: ws) cap p ∧ p (origin (w :: ws))) ∧ refutesSuffixes cap ws

theorem weighted {cap : Nat} {ws : Row} (a : sortedWidths ws)
    (h : refutesSuffixes cap ws) : cost ws ≤ cap := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    obtain ⟨⟨p,k,b⟩,t⟩ := h
    apply costIff.mpr
    refine ⟨?_,ih a.2 t⟩
    have mn : atLeast w (w :: ws) := by
      intro v hv
      rcases PrefixSAT.mem_head_or_tail hv with e|hu
      · subst v
        exact Nat.le_refl _
      · exact a.1 v hu
    exact Nat.le_of_not_lt (fun smaller => threshold mn smaller k b)

theorem widthFour {cap : Nat} {p : Support}
    (h : Proof [4,4,4,4] cap p) (one : p [0,0,0,0]) : 7 ≤ cap := by
  have mn : atLeast 4 [4,4,4,4] := by
    intro w hw
    repeat
      rcases PrefixSAT.mem_head_or_tail hw with e|hw
      · subst w
        exact Nat.le_refl _
    cases hw
  exact Nat.le_of_not_lt (fun smaller => threshold mn smaller h one)

theorem mixedWidths {cap : Nat} (h : refutesSuffixes cap [2,3,7,7]) : 8 ≤ cap := by
  have a : sortedWidths [2,3,7,7] := by
    refine ⟨?_,?_,?_,?_,True.intro⟩
    all_goals
      intro w hw
      repeat
        rcases PrefixSAT.mem_head_or_tail hw with e|hw
        · subst w
          exact Nat.le_of_ble_eq_true rfl
      cases hw
  exact weighted a h

end Profile
end Transversal
