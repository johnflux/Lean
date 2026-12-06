-- The first worlds (Swap World, Laws World) use Lean's own whole numbers,
-- written ℕ, with the laws everyone learns at school as cards. They are true
-- here (Lean proves them); later, in the Foundations, the player proves them
-- for numbers built from 0 and succ.
-- `rfl` works out plain arithmetic, 3 + 3 = 6, but never algebra: a + 0 = a
-- needs a law.
notation "ℕ" => Nat

theorem add_comm (a b : ℕ) : a + b = b + a := Nat.add_comm a b
theorem add_assoc (a b c : ℕ) : a + b + c = a + (b + c) := Nat.add_assoc a b c
theorem mul_comm (a b : ℕ) : a * b = b * a := Nat.mul_comm a b
theorem mul_assoc (a b c : ℕ) : a * b * c = a * (b * c) := Nat.mul_assoc a b c
theorem mul_add (a b c : ℕ) : a * (b + c) = a * b + a * c := Nat.mul_add a b c
theorem add_mul (a b c : ℕ) : (a + b) * c = a * c + b * c := Nat.add_mul a b c
theorem two_mul (a : ℕ) : 2 * a = a + a := Nat.two_mul a
theorem add_zero (a : ℕ) : a + 0 = a := Nat.add_zero a
-- (what adding one more does: how + is defined, so true by rfl)
theorem add_succ (a b : ℕ) : a + (b + 1) = a + b + 1 := rfl
theorem zero_add (a : ℕ) : 0 + a = a := Nat.zero_add a
theorem succ_add (a b : ℕ) : a + 1 + b = a + b + 1 := Nat.add_right_comm a 1 b
theorem mul_one (a : ℕ) : a * 1 = a := Nat.mul_one a
-- What the numbers are: each is one more than the one before.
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
