module

public import Mathlib
public import A091984.Statement

@[expose] public section

/-!
# The series in `li`

`li x = γ + log (log x) + liSeries (log x)` with `liSeries L = ∑ L^(k+1)/((k+1)(k+1)!)`,
which is `Ei(L) - γ - log L`. Facts used by the bound for π and by the certificate checkers.
-/

namespace A091984

open OMA.S_oeis_a091984 Real

/-- The `k`-th term of the series in `li`, as a function of `L = log x`. -/
noncomputable def liTerm (L : ℝ) (k : ℕ) : ℝ :=
  L ^ (k + 1) / ((k + 1 : ℝ) * (Nat.factorial (k + 1) : ℝ))

/-- The series in `li`, as a function of `L = log x`. -/
noncomputable def liSeries (L : ℝ) : ℝ := ∑' k : ℕ, liTerm L k

theorem li_eq (x : ℝ) : li x = eulerMascheroniConstant + log (log x) + liSeries (log x) := rfl

/-- Each term is dominated by the exponential series term `|L|^(k+1)/(k+1)!`. -/
theorem liTerm_summable (L : ℝ) : Summable (liTerm L) := by
  have h : Summable (fun k : ℕ => |L| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial |L|)
  refine Summable.of_norm_bounded h fun k => ?_
  have hf : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  unfold liTerm
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ))]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) (by positivity)
    (le_mul_of_one_le_left (by positivity) hf)

/-- Each term is nonnegative for `L ≥ 0`. -/
private lemma liTerm_nonneg {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : 0 ≤ liTerm L k :=
  div_nonneg (pow_nonneg hL _) (by positivity)

/-- Partial sums are lower bounds for nonnegative `L`. -/
theorem sum_range_le_liSeries {L : ℝ} (hL : 0 ≤ L) (K : ℕ) :
    ∑ k ∈ Finset.range K, liTerm L k ≤ liSeries L :=
  (liTerm_summable L).sum_le_tsum _ (fun k _ => liTerm_nonneg hL k)

/-- Ratio of consecutive terms: `liTerm L (k+1) = liTerm L k * (L (k+1) / (k+2)²)`. -/
private lemma liTerm_succ_eq (L : ℝ) (k : ℕ) :
    liTerm L (k + 1) = liTerm L k * (L * ((k : ℝ) + 1) / ((k : ℝ) + 2) ^ 2) := by
  unfold liTerm
  rw [Nat.factorial_succ (k + 1)]
  push_cast
  field_simp
  ring

/-- Once `2L ≤ k + 2`, the term at `k + 1` is at most half the term at `k`. -/
private lemma liTerm_succ_le_half {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 2 * L ≤ (k : ℝ) + 2) :
    liTerm L (k + 1) ≤ liTerm L k / 2 := by
  have hfac : L * ((k : ℝ) + 1) / ((k : ℝ) + 2) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  rw [liTerm_succ_eq]
  have := mul_le_mul_of_nonneg_left hfac (liTerm_nonneg hL k)
  linarith

/-- Tail bound: once `2L ≤ K + 2`, consecutive terms at least halve, so the tail is at most
twice its first term. -/
theorem liSeries_le_sum_range_add {L : ℝ} (hL : 0 ≤ L) {K : ℕ} (hK : 2 * L ≤ (K : ℝ) + 2) :
    liSeries L ≤ ∑ k ∈ Finset.range K, liTerm L k + 2 * liTerm L K := by
  have hs := liTerm_summable L
  have hsplit := hs.sum_add_tsum_nat_add K
  -- Tail terms decay geometrically with ratio 1/2 from index K on.
  have hbound : ∀ j : ℕ, liTerm L (j + K) ≤ liTerm L K * (1 / 2) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hk : 2 * L ≤ ((j + K : ℕ) : ℝ) + 2 := by
        push_cast
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        linarith
      calc liTerm L (j + 1 + K) = liTerm L ((j + K) + 1) := by ring_nf
        _ ≤ liTerm L (j + K) / 2 := liTerm_succ_le_half hL hk
        _ ≤ liTerm L K * (1 / 2) ^ j / 2 := by linarith [ih]
        _ = liTerm L K * (1 / 2) ^ (j + 1) := by rw [pow_succ]; ring
  have htail : ∑' j, liTerm L (j + K) ≤ ∑' j, liTerm L K * (1 / 2) ^ j :=
    Summable.tsum_le_tsum hbound ((summable_nat_add_iff K).mpr hs)
      (summable_geometric_two.mul_left _)
  rw [tsum_mul_left, tsum_geometric_two] at htail
  unfold liSeries
  rw [← hsplit]
  linarith

theorem liSeries_monotoneOn : MonotoneOn liSeries (Set.Ici 0) := by
  intro a ha b _ hab
  have ha' : 0 ≤ a := ha
  refine Summable.tsum_le_tsum (fun k => ?_) (liTerm_summable a) (liTerm_summable b)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha' hab _) (by positivity)

/-- `li` is monotone on `[2, ∞)`. -/
theorem li_monotoneOn : MonotoneOn li (Set.Ici 2) := by
  intro x hx y hy hxy
  have hx2 : (2 : ℝ) ≤ x := hx
  have hy2 : (2 : ℝ) ≤ y := hy
  have hlx : 0 < log x := Real.log_pos (by linarith)
  have hlxy : log x ≤ log y := Real.log_le_log (by linarith) hxy
  have hloglog : log (log x) ≤ log (log y) := Real.log_le_log hlx hlxy
  have hS : liSeries (log x) ≤ liSeries (log y) :=
    liSeries_monotoneOn (Set.mem_Ici.mpr hlx.le) (Set.mem_Ici.mpr (by linarith)) hlxy
  rw [li_eq, li_eq]
  linarith

theorem li_two_nonneg : 0 ≤ li 2 := by
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hl2' : (0.6931 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hinv : (log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hl2 (by norm_num)]
    norm_num
    linarith
  have hloglog : 1 - (log 2)⁻¹ ≤ log (log 2) := Real.one_sub_inv_le_log_of_pos hl2
  have hS : log 2 ≤ liSeries (log 2) := by
    have := sum_range_le_liSeries hl2.le 1
    simpa [liTerm] using this
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  rw [li_eq]
  linarith

/-- `∑ uⁿ/(n+1)! = (eᵘ - 1)/u` for `u ≠ 0`, from the exponential series.
Adapted from PrimeNumberTheoremAnd (Apache-2.0), IEANTN/LiSeries.lean. -/
private lemma hasSum_exp_sub_one_div {u : ℝ} (hu : u ≠ 0) :
    HasSum (fun n : ℕ => u ^ n / ((n + 1).factorial : ℝ)) ((exp u - 1) / u) := by
  have h := NormedSpace.expSeries_div_hasSum_exp u
  rw [show NormedSpace.exp u = exp u from congr_fun exp_eq_exp_ℝ.symm u] at h
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at h
  have key : ∀ n : ℕ, u ^ (n + 1) / ((n + 1).factorial : ℝ) = u * (u ^ n / ((n + 1).factorial : ℝ)) :=
    fun n => by rw [pow_succ u n]; ring
  simp_rw [key] at h
  rwa [show exp u - 1 = u * ((exp u - 1) / u) from by field_simp, hasSum_mul_left_iff hu] at h

/-- The series in `li` is differentiable away from `0` with derivative `(e^L - 1)/L`:
differentiate `liTerm` termwise on the ball of radius `|L| + 1`, where the derivative terms are
dominated by `Rⁿ/n!`. -/
private lemma hasDerivAt_liSeries {L : ℝ} (hL : L ≠ 0) :
    HasDerivAt liSeries ((exp L - 1) / L) L := by
  have hu : Summable (fun n : ℕ => (|L| + 1) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial _
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (x : ℝ) => x ^ (n + 1) / ((n + 1 : ℝ) * ((n + 1).factorial : ℝ)))
    (g' := fun (n : ℕ) (x : ℝ) => x ^ n / ((n + 1).factorial : ℝ))
    (u := fun n : ℕ => (|L| + 1) ^ n / (n.factorial : ℝ))
    (t := Set.Ioo (-(|L| + 1)) (|L| + 1)) (y₀ := 0) hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by
      have := (hasDerivAt_pow (n + 1) y).div_const ((n + 1 : ℝ) * ((n + 1).factorial : ℝ))
      convert this using 1
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp)
    (fun n y hy => by
      have hyR : |y| ≤ |L| + 1 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1).factorial : ℝ))]
      gcongr
      exact Nat.le_succ n)
    (by constructor <;> linarith [abs_nonneg L]) (liTerm_summable 0)
    (y := L) ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩
  have hL' : HasDerivAt liSeries (∑' n : ℕ, L ^ n / ((n + 1).factorial : ℝ)) L := key
  rwa [(hasSum_exp_sub_one_div hL).tsum_eq] at hL'

/-- `li` is differentiable on `(1, ∞)` with derivative `1 / log x`. -/
private lemma hasDerivAt_li {x : ℝ} (hx : 1 < x) : HasDerivAt li (1 / log x) x := by
  have hx0 : 0 < x := by linarith
  have hlog : log x ≠ 0 := (Real.log_pos hx).ne'
  have h1 := (Real.hasDerivAt_log hx0.ne').log hlog
  have h2 := (hasDerivAt_liSeries hlog).comp x (Real.hasDerivAt_log hx0.ne')
  have hfun : li = fun y => eulerMascheroniConstant + log (log y) + liSeries (log y) :=
    funext li_eq
  have hli : HasDerivAt (fun y => eulerMascheroniConstant + log (log y) + liSeries (log y))
      (x⁻¹ / log x + (exp (log x) - 1) / log x * x⁻¹) x := (h1.const_add _).add h2
  rw [hfun]
  refine hli.congr_deriv ?_
  rw [Real.exp_log hx0]
  field_simp
  ring

/-- Integration by parts against the derivative `d/dx li x = 1 / log x` (for `x > 1`):
`x / log x + ∫₂ˣ dt / log² t = li x - li 2 + 2 / log 2`. The integrand is written as in Mathlib's
`Chebyshev.primeCounting_eq_theta_div_log_add_integral` with `θ t` replaced by `t`. -/
theorem div_log_add_integral_eq {x : ℝ} (hx : 2 ≤ x) :
    x / log x + ∫ t in (2 : ℝ)..x, t / (t * log t ^ 2) = li x - li 2 + 2 / log 2 := by
  have hmem : ∀ t ∈ Set.uIcc (2 : ℝ) x, 1 < t := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  -- `li x - x / log x` has derivative `1 / log² x`.
  have hderivF : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s => li s - s / log s) (t / (t * log t ^ 2)) t := by
    intro t ht
    have ht1 := hmem t ht
    have ht0 : t ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
    have hlog : log t ≠ 0 := (Real.log_pos ht1).ne'
    have hdiv := (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hlog
    have hF := (hasDerivAt_li ht1).sub hdiv
    convert hF using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => t / (t * log t ^ 2)) (Set.uIcc 2 x) := by
    refine ContinuousOn.div continuous_id.continuousOn ?_ ?_
    · refine continuous_id.continuousOn.mul ((ContinuousOn.log continuous_id.continuousOn ?_).pow 2)
      exact fun t ht => (by linarith [hmem t ht] : (0 : ℝ) < t).ne'
    · intro t ht
      exact mul_ne_zero (by linarith [hmem t ht] : (0 : ℝ) < t).ne'
        (pow_ne_zero 2 (Real.log_pos (hmem t ht)).ne')
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => li s - s / log s) (f' := fun t => t / (t * log t ^ 2)) hderivF
    hcont.intervalIntegrable
  linarith

end A091984
