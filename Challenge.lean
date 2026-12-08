module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

/-!
# OEIS A091984: the one-step gap fails, given Schoenfeld's bound for ψ

Start at `10^n` and iterate `x ↦ π(x)` until it reaches `0`, and `x ↦ ⌊li x⌋` (with `1 ↦ 0`) until it
reaches `0`. A comment on OEIS A091984 asks whether the second orbit always takes exactly one step more
than the first. The definitions below are those of the Left to Solve statement `OMA.S_oeis_a091984.main`
(`statements/oeis-a091984.lean` in `lefttosolve2/open-math-agents`, Apache-2.0, by ATLAS33137), copied verbatim.

The theorems say that the answer is no if the Riemann hypothesis holds (Mathlib's `RiemannHypothesis`), and
more precisely if `|ψ(x) - x| < √x (log x)² / (8π)` for all `x ≥ 73.2`, a bound that Schoenfeld
(Math. Comp. 30 (1976), Theorem 10) proved from the Riemann hypothesis. Under these hypotheses the gap fails at
`n = 88`: the prime-counting orbit of `10^88` reaches `0` within 53 steps, while the `li` orbit is still nonzero
after 54 steps.
-/

namespace OMA.S_oeis_a091984

/-- The unoffset logarithmic integral on the inputs used by the recurrence. -/
noncomputable def li (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log x) +
    ∑' k : ℕ, (Real.log x) ^ (k + 1) / ((k + 1 : ℝ) * (Nat.factorial (k + 1) : ℝ))

/-- One step of the `li` recurrence: `0` and `1` go to `0`, and `n ≥ 2` goes to `⌊li n⌋`. -/
noncomputable def liStep (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else ⌊li n⌋₊

/-- The orbit reaches zero at step k for the first time. -/
def firstZero (f : ℕ → ℕ) (x k : ℕ) : Prop :=
  f^[k] x = 0 ∧ ∀ j < k, f^[j] x ≠ 0

end OMA.S_oeis_a091984

namespace A091984

open OMA.S_oeis_a091984

/-- If Schoenfeld's bound for the Chebyshev function `ψ` holds, then the Left to Solve statement
`OMA.S_oeis_a091984.main` is false: some `n > 0` has no `k` with `π` first reaching `0` after `k` steps
from `10^n` and `liStep` first reaching `0` after `k + 1` steps. -/
theorem not_main_of_schoenfeldPsi
    (h : ∀ x : ℝ, (73.2 : ℝ) ≤ x → |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x)^2 / (8 * Real.pi)) :
    ¬ ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      firstZero Nat.primeCounting (10 ^ n) k ∧ firstZero liStep (10 ^ n) (k + 1) := by
  sorry

/-- If the Riemann hypothesis holds, then the Left to Solve statement `OMA.S_oeis_a091984.main` is false. -/
theorem not_main_of_riemannHypothesis (h : RiemannHypothesis) :
    ¬ ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      firstZero Nat.primeCounting (10 ^ n) k ∧ firstZero liStep (10 ^ n) (k + 1) := by
  sorry

/-- From `10^88`, the `li` orbit is still nonzero after 54 steps. No hypothesis is needed. -/
theorem liStep_iterate_54_ne_zero : liStep^[54] (10 ^ 88) ≠ 0 := by
  sorry

/-- If the Riemann hypothesis holds, the prime-counting orbit of `10^88` reaches `0` within 53 steps. -/
theorem primeCounting_iterate_53_of_riemannHypothesis (h : RiemannHypothesis) :
    Nat.primeCounting^[53] (10 ^ 88) = 0 := by
  sorry

/-- If the Riemann hypothesis holds, the one-step gap fails at `n = 88`: no `k` has `π` first reaching `0`
after `k` steps from `10^88` and `liStep` first reaching `0` after `k + 1` steps. -/
theorem not_gap_88_of_riemannHypothesis (h : RiemannHypothesis) :
    ¬ ∃ k : ℕ, firstZero Nat.primeCounting (10 ^ 88) k ∧ firstZero liStep (10 ^ 88) (k + 1) := by
  sorry

end A091984
