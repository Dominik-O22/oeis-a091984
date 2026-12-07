module

public import Mathlib

@[expose] public section

/-!
# The analytic input: Schoenfeld's bound for ψ

Under the Riemann hypothesis, Schoenfeld (Math. Comp. 30 (1976), Theorem 10) proved
`|ψ(x) - x| < √x (log x)² / (8π)` for `x ≥ 73.2`. The text below is the statement of
`BroughanRH.schoenfeldPsi` on Prove2Me (https://prove2.me/theorems/336b159c-9ef0-413f-85d2-71398c16d297),
which is proved there in Lean from the platform's proof of the Riemann hypothesis.
-/

namespace A091984

/-- Schoenfeld's explicit bound for the Chebyshev function `ψ`, valid since RH is proved. -/
def SchoenfeldPsi : Prop :=
  ∀ x : ℝ, (73.2 : ℝ) ≤ x → |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x)^2 / (8 * Real.pi)

end A091984
