-- The game's own natural numbers. Nothing about them is known except the
-- rules below; every other fact is proved by the player, level by level.
set_option pp.fieldNotation false

inductive N where
  | zero : N
  | succ (n : N) : N

namespace N

instance : OfNat N 0 := ⟨zero⟩
instance : OfNat N 1 := ⟨succ zero⟩

-- Induction goals say `0`, not `zero`.
@[induction_eliminator] def rec' {motive : N → Sort u} (zero : motive 0)
    (succ : (n : N) → motive n → motive (succ n)) : (t : N) → motive t
  | .zero => zero
  | .succ n => succ n (rec' zero succ n)

def add : N → N → N
  | a, .zero => a
  | a, .succ b => succ (add a b)
instance : Add N := ⟨add⟩

def mul : N → N → N
  | _, .zero => 0
  | a, .succ b => mul a b + a
instance : Mul N := ⟨mul⟩

-- Rules: the definitions, as cards.
theorem one_eq_succ_zero : (1 : N) = succ 0 := rfl
theorem add_zero (a : N) : a + 0 = a := rfl
theorem add_succ (a b : N) : a + succ b = succ (a + b) := rfl
theorem mul_zero (a : N) : a * 0 = 0 := rfl
theorem mul_succ (a b : N) : a * succ b = a * b + a := rfl

end N
open N
