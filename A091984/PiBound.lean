module

public import A091984.Hypothesis
public import A091984.LiSeries

@[expose] public section

/-!
# An upper bound for π from Schoenfeld's bound for ψ

Abel summation (`Chebyshev.primeCounting_eq_theta_div_log_add_integral`) gives
`π(x) = θ(x)/log x + ∫₂ˣ θ(t)/(t log² t) dt`. Use `θ ≤ ψ < t + √t log² t/(8π)` on `[73.2, x]`,
Chebyshev's `θ(t) ≤ log 4 · t` on `[2, 73.2]`, and `div_log_add_integral_eq`:
the constant is `2/log 2 + (log 4 - 1) · 71.2 / log² 2 ≈ 60.1 ≤ 63`, and `li 2 ≥ 0` is dropped.
-/

namespace A091984

open OMA.S_oeis_a091984 Real MeasureTheory

theorem primeCounting_le (h : SchoenfeldPsi) {x : ℝ} (hx : 100 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      li x + 63 + sqrt x * log x / (8 * π) + sqrt x / (4 * π) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx73 : (73.2 : ℝ) ≤ x := by linarith
  have hL : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
  have hL' : log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLpos : 0 < log 2 := by linarith
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  -- Abel summation for π
  have step1 : (Nat.primeCounting ⌊x⌋₊ : ℝ) =
      Chebyshev.theta x / log x + ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * log t ^ 2) :=
    Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  -- The boundary term, from θ ≤ ψ and Schoenfeld's bound
  have step2 : Chebyshev.theta x / log x ≤ x / log x + sqrt x * log x / (8 * π) := by
    have hψ := (abs_lt.mp (h x hx73)).2
    have hθ := Chebyshev.theta_le_psi x
    have hdiv : Chebyshev.theta x / log x ≤ (x + sqrt x * log x ^ 2 / (8 * π)) / log x :=
      div_le_div_of_nonneg_right (by linarith) hlogx.le
    have hsq : sqrt x * log x ^ 2 / (8 * π) / log x = sqrt x * log x / (8 * π) := by
      field_simp
    rw [add_div] at hdiv
    linarith [hsq]
  -- Integrability of both integrands on the subintervals used below
  have intI : IntervalIntegrable (fun t => Chebyshev.theta t / (t * log t ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx2]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have intG : IntervalIntegrable (fun t : ℝ => t / (t * log t ^ 2)) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx2] at ht
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hl : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have : t * log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hl)
    apply ContinuousAt.continuousWithinAt
    fun_prop
  -- The integral: pointwise bounds on [2, 73.2] and [73.2, x], then the √x integral
  have step3 : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * log t ^ 2) ≤
      (∫ t in (2 : ℝ)..x, t / (t * log t ^ 2)) + 71.2 * ((log 4 - 1) / log 2 ^ 2) +
        sqrt x / (4 * π) := by
    have hlog4' : 1 ≤ log 4 := by linarith
    -- Restrictions of the integrands to the two pieces
    have m2 : (2 : ℝ) ∈ Set.uIcc 2 x := Set.left_mem_uIcc
    have m73 : (73.2 : ℝ) ∈ Set.uIcc 2 x := by
      rw [Set.uIcc_of_le hx2]; exact ⟨by norm_num, hx73⟩
    have sub1 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * log t ^ 2)) volume 2 73.2 :=
      intI.mono_set (Set.uIcc_subset_uIcc m2 m73)
    have sub2 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * log t ^ 2)) volume 73.2 x :=
      intI.mono_set (Set.uIcc_subset_uIcc m73 Set.right_mem_uIcc)
    have gA : IntervalIntegrable (fun t : ℝ => t / (t * log t ^ 2)) volume 2 73.2 :=
      intG.mono_set (Set.uIcc_subset_uIcc m2 m73)
    have gB : IntervalIntegrable (fun t : ℝ => t / (t * log t ^ 2)) volume 73.2 x :=
      intG.mono_set (Set.uIcc_subset_uIcc m73 Set.right_mem_uIcc)
    have kB : IntervalIntegrable (fun t : ℝ => (1 / (2 * sqrt t)) / (4 * π)) volume 73.2 x := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div_const
      apply ContinuousOn.div continuousOn_const
        (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
      intro t ht
      rw [Set.uIcc_of_le hx73] at ht
      have : 0 < sqrt t := Real.sqrt_pos.mpr (by linarith [ht.1])
      exact mul_ne_zero two_ne_zero this.ne'
    -- Pointwise bound on [2, 73.2]: θ t ≤ log 4 · t, and 1/log² t ≤ 1/log² 2
    have ptA : ∀ t ∈ Set.Icc (2 : ℝ) 73.2,
        Chebyshev.theta t / (t * log t ^ 2) ≤ t / (t * log t ^ 2) + (log 4 - 1) / log 2 ^ 2 := by
      intro t ht
      have ht2 : (2 : ℝ) ≤ t := ht.1
      have htpos : 0 < t := by linarith
      have hM : log 2 ≤ log t := Real.log_le_log (by norm_num) ht2
      have hL2 : log 2 ^ 2 ≤ log t ^ 2 := pow_le_pow_left₀ hLpos.le hM 2
      have hg : t / (t * log t ^ 2) = 1 / log t ^ 2 := by
        have : log t ≠ 0 := (Real.log_pos (by linarith)).ne'
        field_simp
      rw [hg]
      calc Chebyshev.theta t / (t * log t ^ 2)
          ≤ log 4 * t / (t * log t ^ 2) :=
            div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x htpos.le)
              (by positivity)
        _ = 1 / log t ^ 2 + (log 4 - 1) * (1 / log t ^ 2) := by
            have : log t ≠ 0 := (Real.log_pos (by linarith)).ne'
            field_simp
            ring
        _ ≤ 1 / log t ^ 2 + (log 4 - 1) / log 2 ^ 2 := by
            rw [mul_one_div]
            have h3 := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ log 4 - 1) (pow_pos hLpos 2) hL2
            linarith
    -- Pointwise bound on [73.2, x]: θ t ≤ t + √t log² t / (8π) from Schoenfeld
    have ptB : ∀ t ∈ Set.Icc (73.2 : ℝ) x,
        Chebyshev.theta t / (t * log t ^ 2) ≤
          t / (t * log t ^ 2) + (1 / (2 * sqrt t)) / (4 * π) := by
      intro t ht
      have ht73 : (73.2 : ℝ) ≤ t := ht.1
      have htpos : 0 < t := by linarith
      have hLt : 0 < log t := Real.log_pos (by linarith)
      have hψt := (abs_lt.mp (h t ht73)).2
      have hθt := Chebyshev.theta_le_psi t
      have hsq : sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
      have hsp : 0 < sqrt t := Real.sqrt_pos.mpr htpos
      calc Chebyshev.theta t / (t * log t ^ 2)
          ≤ (t + sqrt t * log t ^ 2 / (8 * π)) / (t * log t ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = t / (t * log t ^ 2) + (1 / (2 * sqrt t)) / (4 * π) := by
            rw [add_div]
            congr 1
            rw [div_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
            linear_combination (8 * π * log t ^ 2) * hsq
    -- Integrate the two pointwise bounds and the √x integral
    have pA := intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 73.2) sub1
      (gA.add intervalIntegrable_const) ptA
    have pB := intervalIntegral.integral_mono_on hx73 sub2 (gB.add kB) ptB
    rw [intervalIntegral.integral_add gA intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul] at pA
    rw [intervalIntegral.integral_add gB kB] at pB
    have hderiv : ∀ t ∈ Set.uIcc (73.2 : ℝ) x,
        HasDerivAt (fun t => sqrt t / (4 * π)) ((1 / (2 * sqrt t)) / (4 * π)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx73] at ht
      exact (Real.hasDerivAt_sqrt (by linarith [ht.1] : (0 : ℝ) < t).ne').div_const (4 * π)
    have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv kB
    have hnn : 0 ≤ sqrt 73.2 / (4 * π) := by positivity
    have e1 := intervalIntegral.integral_add_adjacent_intervals sub1 sub2
    have e2 := intervalIntegral.integral_add_adjacent_intervals gA gB
    linarith
  -- Integration by parts for the main term
  have step4 : x / log x + ∫ t in (2 : ℝ)..x, t / (t * log t ^ 2) =
      li x - li 2 + 2 / log 2 := div_log_add_integral_eq hx2
  -- Numerical constant
  have step5 : 2 / log 2 + 71.2 * ((log 4 - 1) / log 2 ^ 2) ≤ 63 := by
    rw [hlog4]
    have hL2 : (0.4804 : ℝ) < log 2 ^ 2 := by nlinarith
    have h1 : 2 / log 2 ≤ 2.89 := by rw [div_le_iff₀ hLpos]; nlinarith
    have h2 : 71.2 * ((2 * log 2 - 1) / log 2 ^ 2) ≤ 57.3 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have li2 : 0 ≤ li 2 := li_two_nonneg
  rw [step1]
  linarith

end A091984
