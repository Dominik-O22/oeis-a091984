module

public import Mathlib

@[expose] public section

/-!
# Computable rational bounds for `log`, and for Euler's constant

`logLo q ≤ log q ≤ logHi q` for every rational `q > 0`. Both are computed with rational
arithmetic only, so that `decide +kernel` can evaluate them. Method: `log q = e · log 2 - log (1 - x)`
with `e = expo q` and `x = arg q ∈ [0, 1/2)`. `log 2` is bracketed by `Real.log_two_near_10`, and
`-log (1 - x)` by the truncated series `series x nTerms` with its error bound `tailErr q`
(`Real.abs_log_sub_add_sum_range_le`). Width `logHi q - logLo q` is about `2·|e|·10⁻¹⁰` plus
`2·tailErr`, below `10⁻⁷` for `1/2 ≤ q ≤ 10^100`.
-/

namespace A091984

/-- `log 2` lies within `log2Err` of `log2C` (`Real.log_two_near_10`). -/
def log2C : ℚ := 287209 / 414355

def log2Err : ℚ := 1 / 10 ^ 10

/-- `2 ^ e` for an integer exponent, written with `Nat` powers so the kernel evaluates it. -/
def pow2 (e : ℤ) : ℚ := if 0 ≤ e then 2 ^ e.toNat else 1 / 2 ^ (-e).toNat

/-- The integer `e` with `pow2 e ≤ q < 2 * pow2 e`, for `q > 0`. `Nat.log2` of the numerator
and denominator gives `e` up to one, and one comparison corrects it. -/
def expo (q : ℚ) : ℤ :=
  let e₀ : ℤ := Nat.log2 q.num.natAbs - Nat.log2 q.den
  if q < pow2 e₀ then e₀ - 1 else e₀

/-- `∑ i < n, x ^ (i + 1) / (i + 1)`, the series for `-log (1 - x)`. -/
def series (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => series x n + x ^ (n + 1) / ((n : ℚ) + 1)

/-- Number of series terms. -/
abbrev nTerms : ℕ := 30

/-- Argument of the series: `1 - 1/m` where `m = q / 2^(expo q) ∈ [1, 2)`, so `0 ≤ arg q < 1/2`. -/
def arg (q : ℚ) : ℚ := 1 - pow2 (expo q) / q

/-- Bound on the truncation error of `series (arg q) nTerms`. -/
def tailErr (q : ℚ) : ℚ := arg q ^ (nTerms + 1) / (1 - arg q)

/-- A rational lower bound for `log q`. -/
def logLo (q : ℚ) : ℚ :=
  (expo q : ℚ) * log2C - |(expo q : ℚ)| * log2Err + (series (arg q) nTerms - tailErr q)

/-- A rational upper bound for `log q`. -/
def logHi (q : ℚ) : ℚ :=
  (expo q : ℚ) * log2C + |(expo q : ℚ)| * log2Err + (series (arg q) nTerms + tailErr q)

lemma pow2_eq (e : ℤ) : pow2 e = (2 : ℚ) ^ e := by
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · simp [pow2]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [pow2]
    · have : ¬ (0 ≤ -(n : ℤ)) := by omega
      simp only [pow2, this, ↓reduceIte, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, one_div]

/-- If `2^(e₀-1) ≤ q < 2^(e₀+1)`, the corrected exponent satisfies the `expo` spec. -/
lemma expo_of_bracket {q : ℚ} {e₀ : ℤ} (h1 : (2 : ℚ) ^ (e₀ - 1) ≤ q)
    (h2 : q < (2 : ℚ) ^ (e₀ + 1)) :
    pow2 (if q < pow2 e₀ then e₀ - 1 else e₀) ≤ q ∧
      q < 2 * pow2 (if q < pow2 e₀ then e₀ - 1 else e₀) := by
  have hs : (2 : ℚ) ^ (e₀ + 1) = 2 * 2 ^ e₀ := by rw [zpow_add_one₀ (by norm_num), mul_comm]
  have hd : (2 : ℚ) ^ (e₀ - 1) * 2 = 2 ^ e₀ := by
    rw [zpow_sub_one₀ (by norm_num)]; field_simp
  simp only [pow2_eq]
  split_ifs with h
  · exact ⟨h1, by linarith⟩
  · exact ⟨not_lt.mp h, by linarith⟩

lemma expo_spec {q : ℚ} (hq : 0 < q) : pow2 (expo q) ≤ q ∧ q < 2 * pow2 (expo q) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have ha : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  have hb : 0 < q.den := q.den_pos
  have hqe : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_pos]; exact_mod_cast hnum
    rw [this]; exact (Rat.num_div_den q).symm
  dsimp only [expo]
  generalize q.num.natAbs = a at *
  generalize q.den = b at *
  have hp1 : (2 : ℚ) ^ Nat.log2 a ≤ a := by exact_mod_cast Nat.log2_self_le ha.ne'
  have hp2 : (a : ℚ) < 2 ^ (Nat.log2 a + 1) := by exact_mod_cast (Nat.lt_log2_self (n := a))
  have hr1 : (2 : ℚ) ^ Nat.log2 b ≤ b := by exact_mod_cast Nat.log2_self_le hb.ne'
  have hr2 : (b : ℚ) < 2 ^ (Nat.log2 b + 1) := by exact_mod_cast (Nat.lt_log2_self (n := b))
  apply expo_of_bracket
  · have e1 : (2 : ℚ) ^ ((Nat.log2 a : ℤ) - Nat.log2 b - 1)
        = 2 ^ Nat.log2 a / 2 ^ (Nat.log2 b + 1) := by
      rw [show (Nat.log2 a : ℤ) - Nat.log2 b - 1 = (Nat.log2 a : ℤ) - ((Nat.log2 b + 1 : ℕ) : ℤ)
        by push_cast; ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [e1, hqe, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 : ℚ) ^ Nat.log2 a * b ≤ 2 ^ Nat.log2 a * 2 ^ (Nat.log2 b + 1) :=
          mul_le_mul_of_nonneg_left hr2.le (by positivity)
      _ ≤ a * 2 ^ (Nat.log2 b + 1) := mul_le_mul_of_nonneg_right hp1 (by positivity)
  · have e2 : (2 : ℚ) ^ ((Nat.log2 a : ℤ) - Nat.log2 b + 1)
        = 2 ^ (Nat.log2 a + 1) / 2 ^ Nat.log2 b := by
      rw [show (Nat.log2 a : ℤ) - Nat.log2 b + 1 = ((Nat.log2 a + 1 : ℕ) : ℤ) - Nat.log2 b
        by push_cast; ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [e2, hqe, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc (a : ℚ) * 2 ^ Nat.log2 b < 2 ^ (Nat.log2 a + 1) * 2 ^ Nat.log2 b :=
          mul_lt_mul_of_pos_right hp2 (by positivity)
      _ ≤ 2 ^ (Nat.log2 a + 1) * b := mul_le_mul_of_nonneg_left hr1 (by positivity)

lemma series_cast (x : ℚ) (n : ℕ) :
    ((series x n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [series]
    push_cast
    rfl

/-- `log q = e · log 2 - log (1 - x)` with `x = arg q`. -/
lemma log_decomp {q : ℚ} (hq : 0 < q) :
    Real.log q = (expo q : ℝ) * Real.log 2 - Real.log (1 - (arg q : ℝ)) := by
  have hc : ((pow2 (expo q) : ℚ) : ℝ) = (2 : ℝ) ^ expo q := by
    rw [pow2_eq]; push_cast; rfl
  have ht : 1 - (arg q : ℝ) = ((pow2 (expo q) : ℚ) : ℝ) / (q : ℝ) := by
    unfold arg; push_cast; ring
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [ht, hc, Real.log_div (by positivity) hq0, Real.log_zpow]
  ring

lemma arg_bounds {q : ℚ} (hq : 0 < q) : 0 ≤ arg q ∧ arg q < 1 / 2 := by
  obtain ⟨h1, h2⟩ := expo_spec hq
  have hle : pow2 (expo q) / q ≤ 1 := (div_le_one hq).mpr h1
  have hgt : 1 / 2 < pow2 (expo q) / q := by
    rw [lt_div_iff₀ hq]; linarith
  unfold arg
  constructor <;> linarith

lemma tail_bound {q : ℚ} (hq : 0 < q) :
    |((series (arg q) nTerms : ℚ) : ℝ) + Real.log (1 - (arg q : ℝ))|
      ≤ ((tailErr q : ℚ) : ℝ) := by
  obtain ⟨h0, h1⟩ := arg_bounds hq
  have h0' : (0 : ℝ) ≤ (arg q : ℝ) := by exact_mod_cast h0
  have h1' : (arg q : ℝ) < 1 / 2 := by
    have := Rat.cast_lt (K := ℝ) |>.mpr h1
    push_cast at this; exact this
  have hx : |(arg q : ℝ)| < 1 := by rw [abs_of_nonneg h0']; linarith
  have key := Real.abs_log_sub_add_sum_range_le hx nTerms
  rw [abs_of_nonneg h0', series_cast] at *
  have hE : ((tailErr q : ℚ) : ℝ) = (arg q : ℝ) ^ (nTerms + 1) / (1 - (arg q : ℝ)) := by
    unfold tailErr; push_cast; rfl
  rw [hE]
  simpa using key

theorem logLo_le {q : ℚ} (hq : 0 < q) : (logLo q : ℝ) ≤ Real.log q := by
  have hT := abs_le.mp (tail_bound hq)
  have hlog2 : |Real.log 2 - (log2C : ℝ)| ≤ (log2Err : ℝ) := by
    unfold log2C log2Err; push_cast; exact Real.log_two_near_10
  have hprod : |(expo q : ℝ) * (Real.log 2 - log2C)| ≤ |(expo q : ℝ)| * log2Err := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlog2 (abs_nonneg _)
  have hp := abs_le.mp hprod
  rw [log_decomp hq]
  unfold logLo
  push_cast
  linarith [hp.1, hT.2]

theorem log_le_logHi {q : ℚ} (hq : 0 < q) : Real.log q ≤ (logHi q : ℝ) := by
  have hT := abs_le.mp (tail_bound hq)
  have hlog2 : |Real.log 2 - (log2C : ℝ)| ≤ (log2Err : ℝ) := by
    unfold log2C log2Err; push_cast; exact Real.log_two_near_10
  have hprod : |(expo q : ℝ) * (Real.log 2 - log2C)| ≤ |(expo q : ℝ)| * log2Err := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlog2 (abs_nonneg _)
  have hp := abs_le.mp hprod
  rw [log_decomp hq]
  unfold logHi
  push_cast
  linarith [hp.2, hT.1]

/-- Euler's constant is above `0.57` (needed for `liLower`): `γ` exceeds the term `H₁₀₀ - log 101 ≈ 0.57226`. -/
theorem eulerMascheroniConstant_gt : (57 / 100 : ℝ) < Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 100
  have hH : harmonic 100 = 14466636279520351160221518043104131447711 / 2788815009188499086581352357412492142272 := by
    simp [harmonic, Finset.sum_range_succ]; norm_num
  have hK : logHi 101 < 14466636279520351160221518043104131447711 / 2788815009188499086581352357412492142272 - 57 / 100 := by decide +kernel
  have hK' : ((logHi 101 : ℚ) : ℝ) < ((14466636279520351160221518043104131447711 / 2788815009188499086581352357412492142272 - 57 / 100 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hK
  have hL := log_le_logHi (q := 101) (by norm_num)
  unfold Real.eulerMascheroniSeq at hseq
  rw [hH] at hseq
  push_cast at hK' hseq hL
  norm_num at hseq hK' hL ⊢
  linarith

example : logHi (10^88) - logLo (10^88) ≤ 1/10^7 := by decide +kernel
example : logHi 51640 - logLo 51640 ≤ 1/10^7 := by decide +kernel
example : logHi 2 - logLo 2 ≤ 1/10^7 := by decide +kernel
example : logHi (2026265/10000) - logLo (2026265/10000) ≤ 1/10^7 := by decide +kernel
example : logHi (6931/10000) - logLo (6931/10000) ≤ 1/10^7 := by decide +kernel
example : 0 < logLo 2 := by decide +kernel
example : logHi (1/2) - logLo (1/2) ≤ 1/10^7 := by decide +kernel
example : logHi (10^100) - logLo (10^100) ≤ 1/10^7 := by decide +kernel

end A091984
