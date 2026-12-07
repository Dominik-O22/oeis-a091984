module

public import A091984.Main
public import SchoenfeldRH

@[expose] public section

/-!
# Proof of `Challenge.lean`

The definitions of `Challenge.lean` are in `A091984/Statement.lean`, and `A091984.disproof` proves the theorem
with the hypothesis and the conclusion folded into `SchoenfeldPsi` and `MainStatement`. The Riemann hypothesis gives
`SchoenfeldPsi` by `SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis` (A. V. Sutherland, schoenfeld-rh-lean,
in `SchoenfeldRH/`).
-/

namespace A091984

open OMA.S_oeis_a091984

theorem not_main_of_schoenfeldPsi
    (h : ∀ x : ℝ, (73.2 : ℝ) ≤ x → |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x)^2 / (8 * Real.pi)) :
    ¬ ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      firstZero Nat.primeCounting (10 ^ n) k ∧ firstZero liStep (10 ^ n) (k + 1) :=
  disproof h

theorem not_main_of_riemannHypothesis (h : RiemannHypothesis) :
    ¬ ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      firstZero Nat.primeCounting (10 ^ n) k ∧ firstZero liStep (10 ^ n) (k + 1) :=
  disproof (SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis h)

end A091984
