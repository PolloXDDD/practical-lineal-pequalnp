import Init

/-! The zero-based input interface for the scalar machine. -/
namespace Ram

/-- Total read function. Reading beyond the end returns zero. -/
def byteAt : List Nat → Nat → Nat
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: bs, i+1 => byteAt bs i

/-- A valid, same-length change confined to address i reverses the answer. -/
def Flip (valid : List Nat → Prop) (sat : List Nat → Prop) (x : List Nat) (i : Nat) : Prop :=
  ∃ y, valid y ∧ y.length = x.length ∧ (∀ j, j ≠ i → byteAt y j = byteAt x j) ∧
    (sat y ↔ ¬ sat x)

end Ram
