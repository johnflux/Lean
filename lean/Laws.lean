-- Laws World uses Lean's own whole numbers, written ℕ, with the laws as
-- cards. The laws are stated for anything with + and × that obeys them
-- (Laws, below), not just ℕ: so the same cards work, unchanged, on R —
-- things we know nothing about except that they obey the laws.
-- `rfl` works out plain arithmetic, 3 + 3 = 6, but never algebra: a + 0 = a
-- needs a law.
notation "ℕ" => Nat
-- (a fact a level gives only for the story — ε ≠ 0 — is never used)
set_option linter.unusedVariables false

class Laws (α : Type) [Add α] [Mul α] [Pow α ℕ] [OfNat α 0] [OfNat α 2] : Prop where
  add_comm (a b : α) : a + b = b + a
  add_assoc (a b c : α) : a + b + c = a + (b + c)
  mul_comm (a b : α) : a * b = b * a
  mul_assoc (a b c : α) : a * b * c = a * (b * c)
  mul_add (a b c : α) : a * (b + c) = a * b + a * c
  add_mul (a b c : α) : (a + b) * c = a * c + b * c
  add_zero (a : α) : a + 0 = a
  zero_add (a : α) : 0 + a = a
  two_mul (a : α) : 2 * a = a + a
  sq (a : α) : a ^ 2 = a * a

section
variable {α : Type} [Add α] [Mul α] [Pow α ℕ] [OfNat α 0] [OfNat α 2] [Laws α]
theorem add_comm (a b : α) : a + b = b + a := Laws.add_comm a b
theorem add_assoc (a b c : α) : a + b + c = a + (b + c) := Laws.add_assoc a b c
theorem mul_comm (a b : α) : a * b = b * a := Laws.mul_comm a b
theorem mul_assoc (a b c : α) : a * b * c = a * (b * c) := Laws.mul_assoc a b c
theorem mul_add (a b c : α) : a * (b + c) = a * b + a * c := Laws.mul_add a b c
theorem add_mul (a b c : α) : (a + b) * c = a * c + b * c := Laws.add_mul a b c
theorem add_zero (a : α) : a + 0 = a := Laws.add_zero a
theorem zero_add (a : α) : 0 + a = a := Laws.zero_add a
theorem two_mul (a : α) : 2 * a = a + a := Laws.two_mul a
theorem sq (a : α) : a ^ 2 = a * a := Laws.sq a
-- (so the Shuffle card, ac_rfl, can reorder + and × wherever the laws hold)
instance : Std.Associative (α := α) (· + ·) := ⟨Laws.add_assoc⟩
instance : Std.Commutative (α := α) (· + ·) := ⟨Laws.add_comm⟩
instance : Std.Associative (α := α) (· * ·) := ⟨Laws.mul_assoc⟩
instance : Std.Commutative (α := α) (· * ·) := ⟨Laws.mul_comm⟩
end

instance : Laws ℕ where
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  mul_comm := Nat.mul_comm
  mul_assoc := Nat.mul_assoc
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul
  add_zero := Nat.add_zero
  zero_add := Nat.zero_add
  two_mul := Nat.two_mul
  sq := Nat.pow_two

-- R: things we know nothing about — numbers, functions, shapes? — except
-- that they can be added and multiplied, and obey the laws.
axiom R : Type
axiom R.add : Add R
axiom R.mul : Mul R
axiom R.pow : Pow R ℕ
axiom R.ofNat (n : ℕ) : OfNat R n
attribute [instance] R.add R.mul R.pow R.ofNat
axiom R.laws : Laws R
attribute [instance] R.laws

-- What adding one more does: how + is defined, so true by rfl.
theorem add_succ (a b : ℕ) : a + (b + 1) = a + b + 1 := rfl
theorem succ_add (a b : ℕ) : a + 1 + b = a + b + 1 := Nat.add_right_comm a 1 b
-- Multiplying: one more lot of b.
theorem succ_mul (a b : ℕ) : (a + 1) * b = a * b + b := Nat.succ_mul a b
theorem one_mul (a : ℕ) : 1 * a = a := Nat.one_mul a
theorem mul_one (a : ℕ) : a * 1 = a := Nat.mul_one a
-- What the numbers are: each is one more than the one before.
theorem one_eq : 1 = 0 + 1 := rfl
theorem two_eq : 2 = 1 + 1 := rfl
theorem three_eq : 3 = 2 + 1 := rfl
theorem four_eq : 4 = 3 + 1 := rfl

-- A strict rfl, for levels that ask *why* 2 + 2 = 4: it closes a goal only
-- when both sides are written exactly the same, working nothing out.
open Lean Elab Tactic Meta in
elab "same_sides" : tactic => liftMetaTactic fun g => do
  let t ← instantiateMVars (← g.getType)
  let some (_, l, r) := t.consumeMData.eq? | throwError "not an equation"
  unless l == r do throwError "the two sides aren't written the same"
  g.assign (← mkEqRefl l)
  return []
