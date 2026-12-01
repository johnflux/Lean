-- Definitions for the worlds built on Mathlib's real numbers.
-- (The REPL imports Mathlib first; this is elaborated on top.)

/-- `a` tends to `t`: however close you ask for (any ε > 0), from some
point N onwards every term of the sequence is that close to `t`. -/
def TendsTo (a : ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - t| < ε
