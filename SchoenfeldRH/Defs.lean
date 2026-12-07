module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section


/-!
# Schoenfeld's explicit Chebyshev bound: statements

`Chebyshev.psi` and `RiemannHypothesis` are Mathlib's.
-/

namespace SchoenfeldRH

/-- Schoenfeld's bound, non-strict form: `|ψ(x) - x| ≤ √x (log x)² / (8π)` for all real `x ≥ 73.2`. -/
def SchoenfeldBound : Prop :=
  ∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)

/-- Schoenfeld's bound, strict form (as in Schoenfeld 1976, Theorem 10). -/
def SchoenfeldBoundStrict : Prop :=
  ∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)

theorem SchoenfeldBoundStrict.schoenfeldBound (h : SchoenfeldBoundStrict) : SchoenfeldBound :=
  fun x hx => (h x hx).le

end SchoenfeldRH
