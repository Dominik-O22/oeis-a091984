module

public import A091984.LiSeries

@[expose] public section

/-!
# Envelopes of monotone orbits

If `f` is monotone, an upper envelope of an orbit that reaches `0` forces the orbit to reach `0`
no later, and a lower envelope that stays `≥ 1` keeps the orbit away from `0`.
-/

namespace A091984

open OMA.S_oeis_a091984

/-- `liStep` is monotone: `li` is monotone on `[2, ∞)` and `liStep` is `0` below `2`. -/
theorem liStep_mono : Monotone liStep := by
  intro m n hmn
  unfold liStep
  by_cases hn : n ≤ 1
  · simp [hn, show m ≤ 1 by omega]
  by_cases hm : m ≤ 1
  · simp [hm]
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hli : li m ≤ li n := li_monotoneOn (Set.mem_Ici.2 h2m) (Set.mem_Ici.2 h2n)
    (by exact_mod_cast hmn)
  simp only [hn, hm, ite_false]
  exact Nat.floor_le_floor hli

/-- An upper envelope `u` of the orbit of `x` (with `x ≤ u 0`, `f (u j) ≤ u (j + 1)`) that reaches
`0` at step `K` forces `f^[K] x = 0`. -/
theorem iterate_eq_zero_of_upper {f : ℕ → ℕ} (hf : Monotone f) (u : ℕ → ℕ) {x K : ℕ}
    (h0 : x ≤ u 0) (hstep : ∀ j < K, f (u j) ≤ u (j + 1)) (hK : u K = 0) : f^[K] x = 0 := by
  have key : ∀ j ≤ K, f^[j] x ≤ u j := by
    intro j
    induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply']
      exact (hf (ih (by omega))).trans (hstep j (by omega))
  have := key K le_rfl
  rw [hK] at this
  omega

/-- A lower envelope `v` of the orbit of `x` (with `v 0 ≤ x`, `v (j + 1) ≤ f (v j)`) that is at
least `1` at step `K` forces `f^[K] x ≠ 0`. -/
theorem iterate_ne_zero_of_lower {f : ℕ → ℕ} (hf : Monotone f) (v : ℕ → ℕ) {x K : ℕ}
    (h0 : v 0 ≤ x) (hstep : ∀ j < K, v (j + 1) ≤ f (v j)) (hK : 1 ≤ v K) : f^[K] x ≠ 0 := by
  have key : ∀ j ≤ K, v j ≤ f^[j] x := by
    intro j
    induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply']
      exact (hstep j (by omega)).trans (hf (ih (by omega)))
  have := key K le_rfl
  omega

end A091984
