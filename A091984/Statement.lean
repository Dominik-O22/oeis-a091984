module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

/-!
# OEIS A091984: the Left to Solve statement

Copied from `statements/oeis-a091984.lean` in `lefttosolve2/open-math-agents` (Apache-2.0,
statement by @ATLAS33137). The definitions are verbatim. The theorem `main` there is stated here
as the proposition `MainStatement`, with the same text.
-/

namespace OMA.S_oeis_a091984

/-- The unoffset logarithmic integral on the inputs used by the recurrence. -/
noncomputable def li (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log x) +
    ∑' k : ℕ, (Real.log x) ^ (k + 1) / ((k + 1 : ℝ) * (Nat.factorial (k + 1) : ℝ))

noncomputable def liStep (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else ⌊li n⌋₊

/-- The orbit reaches zero at step k for the first time. -/
def firstZero (f : ℕ → ℕ) (x k : ℕ) : Prop :=
  f^[k] x = 0 ∧ ∀ j < k, f^[j] x ≠ 0

/-- Hilliard's proposed gap for every positive decimal exponent: the type of `main`. -/
def MainStatement : Prop := ∀ n : ℕ, 0 < n → ∃ k : ℕ,
    firstZero Nat.primeCounting (10 ^ n) k ∧ firstZero liStep (10 ^ n) (k + 1)

end OMA.S_oeis_a091984
