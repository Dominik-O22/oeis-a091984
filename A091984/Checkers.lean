module

public import A091984.LogBounds
public import A091984.PiBound

@[expose] public section

/-!
# Step checkers for the orbit certificates

`piStepOK u s u'` certifies `π u ≤ u'` (given `SchoenfeldPsi`), with `s ≥ √u` supplied by the
certificate; `liStepOK v v'` certifies `v' ≤ liStep v`. Both are Boolean functions in rational
arithmetic, evaluated by `decide +kernel` in `Certificates.lean`.
-/

namespace A091984

open OMA.S_oeis_a091984 Real

/-- The term recursion: from `(t, acc)` with `t = L^(k+1)/(k+1)!`, add the terms `k, …, k+K-1`. -/
def seriesGo (L : ℚ) : ℕ → ℕ → ℚ × ℚ → ℚ × ℚ
  | _, 0, p => p
  | k, K + 1, p => seriesGo L (k + 1) K (p.1 * L / (k + 2), p.2 + p.1 / (k + 1))

/-- `(L^(K+1)/(K+1)!, ∑_{k<K} liTerm L k)`. -/
def seriesState (L : ℚ) (K : ℕ) : ℚ × ℚ := seriesGo L 0 K (L, 0)

/-- Invariant of `seriesGo`: starting at term `k` with `t = L^(k+1)/(k+1)!` and partial sum
`∑_{i<k}`, after `K` steps the state is `(L^(k+K+1)/(k+K+1)!, ∑_{i<k+K})`. -/
private theorem seriesGo_spec (L : ℚ) (K : ℕ) : ∀ (k : ℕ) (t acc : ℚ),
    (t : ℝ) = (L : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) →
    (acc : ℝ) = ∑ i ∈ Finset.range k, liTerm (L : ℝ) i →
    ((seriesGo L k K (t, acc)).1 : ℝ) = (L : ℝ) ^ (k + K + 1) / (Nat.factorial (k + K + 1) : ℝ) ∧
    ((seriesGo L k K (t, acc)).2 : ℝ) = ∑ i ∈ Finset.range (k + K), liTerm (L : ℝ) i := by
  induction K with
  | zero =>
    intro k t acc ht hacc
    simp only [seriesGo, add_zero]
    exact ⟨ht, hacc⟩
  | succ K ih =>
    intro k t acc ht hacc
    have ht' : ((t * L / (k + 2) : ℚ) : ℝ) = (L : ℝ) ^ (k + 1 + 1) / (Nat.factorial (k + 1 + 1) : ℝ) := by
      push_cast [Nat.factorial_succ] at *
      rw [ht]
      field_simp
      ring
    have hacc' : ((acc + t / (k + 1) : ℚ) : ℝ) = ∑ i ∈ Finset.range (k + 1), liTerm (L : ℝ) i := by
      push_cast at *
      rw [hacc, Finset.sum_range_succ, ht, liTerm]
      push_cast [Nat.factorial_succ]
      field_simp
    have := ih (k + 1) _ _ ht' hacc'
    simp only [seriesGo]
    rw [show k + (K + 1) + 1 = k + 1 + K + 1 by omega, show k + (K + 1) = k + 1 + K by omega]
    exact this

theorem seriesState_fst (L : ℚ) (K : ℕ) :
    ((seriesState L K).1 : ℝ) = (L : ℝ) ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) := by
  have h := (seriesGo_spec L K 0 L 0 (by simp) (by simp)).1
  simpa [seriesState] using h

theorem seriesState_snd (L : ℚ) (K : ℕ) :
    ((seriesState L K).2 : ℝ) = ∑ k ∈ Finset.range K, liTerm (L : ℝ) k := by
  have h := (seriesGo_spec L K 0 L 0 (by simp) (by simp)).2
  simpa [seriesState] using h

/-- Number of series terms used at `L`; at least `2L`, so `liSeries_le_sum_range_add` applies. -/
def numTerms (L : ℚ) : ℕ := 2 * L.ceil.toNat + 10

/-- An upper bound for `li x` when `log x ≤ L` (uses `γ < 2/3`). -/
def liUpper (L : ℚ) : ℚ :=
  let K := numTerms L
  let st := seriesState L K
  2 / 3 + logHi L + st.2 + 2 * (st.1 / (K + 1))

/-- A lower bound for `li x` when `0 < L ≤ log x` (uses `γ > 0.57`). -/
def liLower (L : ℚ) : ℚ :=
  57 / 100 + logLo L + (seriesState L (numTerms L)).2

/-- A rational lower bound for `π` (`Real.pi_gt_d6`). -/
def piLo : ℚ := 3141592 / 1000000

/-- Round up to a multiple of `2⁻⁴⁰`; keeps the denominators in the series small. -/
def roundUp (q : ℚ) : ℚ := (⌈q * 2 ^ 40⌉ : ℚ) / 2 ^ 40

/-- Round down to a multiple of `2⁻⁴⁰`. -/
def roundDown (q : ℚ) : ℚ := (⌊q * 2 ^ 40⌋ : ℚ) / 2 ^ 40

theorem le_roundUp (q : ℚ) : q ≤ roundUp q := by
  unfold roundUp
  rw [le_div_iff₀ (by norm_num)]
  exact Int.le_ceil _

theorem roundDown_le (q : ℚ) : roundDown q ≤ q := by
  unfold roundDown
  rw [div_le_iff₀ (by norm_num)]
  exact Int.floor_le _

/-- One step of the upper envelope of the prime-counting orbit: certifies `π u ≤ u'`. -/
def piStepOK (u s u' : ℕ) : Bool :=
  let L := roundUp (logHi u)
  decide (100 ≤ u) && decide (u ≤ s * s) && decide (0 < L) &&
    decide (liUpper L + 63 + s * L / (8 * piLo) + s / (4 * piLo) ≤ u')

/-- One step of the lower envelope of the `liStep` orbit: certifies `v' ≤ liStep v`. -/
def liStepOK (v v' : ℕ) : Bool :=
  let L := roundDown (logLo v)
  decide (2 ≤ v) && decide (0 < L) && decide ((v' : ℚ) ≤ liLower L)

theorem piStepOK_sound (h : SchoenfeldPsi) {u s u' : ℕ} (hc : piStepOK u s u' = true) :
    Nat.primeCounting u ≤ u' := by
  simp only [piStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hu, hus⟩, hL⟩, hK⟩ := hc
  set L : ℚ := roundUp (logHi u) with hLdef
  have hu1 : (100 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hupos : (0 : ℝ) < Real.log u := Real.log_pos (by linarith)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  -- `log u ≤ logHi u ≤ L`
  have hlogu_le : Real.log u ≤ (L : ℝ) := by
    have h1 := log_le_logHi (q := (u : ℚ)) (by exact_mod_cast (by omega : 0 < u))
    have h2 : logHi u ≤ L := le_roundUp _
    have h3 : ((logHi u : ℚ) : ℝ) ≤ (L : ℝ) := Rat.cast_le.mpr h2
    rw [Rat.cast_natCast] at h1
    linarith
  -- `2L ≤ K + 2` for the number of series terms `K = numTerms L`
  have hKq : 2 * L ≤ ((numTerms L : ℕ) : ℚ) + 2 := by
    unfold numTerms
    have a1 : L ≤ (L.ceil : ℚ) := Rat.le_ceil
    have a2 : (L.ceil : ℤ) ≤ (L.ceil.toNat : ℤ) := Int.self_le_toNat _
    have a3 : ((L.ceil : ℤ) : ℚ) ≤ ((L.ceil.toNat : ℤ) : ℚ) := by exact_mod_cast a2
    push_cast at a3 ⊢
    linarith
  have hKr : 2 * (L : ℝ) ≤ ((numTerms L : ℕ) : ℝ) + 2 := by exact_mod_cast hKq
  -- Upper bound for `li u`
  have hli : li (u : ℝ) ≤ 2 / 3 + (logHi L : ℝ) +
      ∑ k ∈ Finset.range (numTerms L), liTerm (L : ℝ) k + 2 * liTerm (L : ℝ) (numTerms L) := by
    rw [li_eq]
    have hg := Real.eulerMascheroniConstant_lt_two_thirds
    have hlog : Real.log (Real.log u) ≤ (logHi L : ℝ) :=
      (Real.log_le_log hupos hlogu_le).trans (log_le_logHi hL)
    have hS : liSeries (Real.log u) ≤ liSeries (L : ℝ) :=
      liSeries_monotoneOn (Set.mem_Ici.mpr hupos.le) (Set.mem_Ici.mpr hLr.le) hlogu_le
    have hT := liSeries_le_sum_range_add hLr.le hKr
    linarith
  -- The partial sum and the tail term, as they appear in `liUpper`
  have hT : liTerm (L : ℝ) (numTerms L) =
      ((seriesState L (numTerms L)).1 : ℝ) / ((numTerms L : ℝ) + 1) := by
    unfold liTerm
    rw [seriesState_fst, div_div, mul_comm ((numTerms L : ℝ) + 1)]
  have hU : ((liUpper L : ℚ) : ℝ) = 2 / 3 + (logHi L : ℝ) +
      ∑ k ∈ Finset.range (numTerms L), liTerm (L : ℝ) k + 2 * liTerm (L : ℝ) (numTerms L) := by
    rw [← seriesState_snd, hT]
    unfold liUpper
    push_cast
    ring
  -- `√u ≤ s`, and the two error terms are dominated
  have hpi : ((piLo : ℚ) : ℝ) < π := by
    have := Real.pi_gt_d6
    unfold piLo
    norm_num
    linarith
  have hsqrt : √(u : ℝ) ≤ s := by
    calc √(u : ℝ) ≤ √((s : ℝ) * s) := Real.sqrt_le_sqrt (by exact_mod_cast hus)
      _ = s := Real.sqrt_mul_self (Nat.cast_nonneg s)
  have hsqnn : 0 ≤ √(u : ℝ) := Real.sqrt_nonneg _
  have hA : √(u : ℝ) * Real.log u ≤ s * L :=
    mul_le_mul hsqrt hlogu_le hupos.le (Nat.cast_nonneg s)
  have hpiLo : (0 : ℝ) < ((piLo : ℚ) : ℝ) := by
    have := Real.pi_gt_d6
    unfold piLo
    norm_num
  have t1 : √(u : ℝ) * Real.log u / (8 * π) ≤ (s : ℝ) * L / (8 * ((piLo : ℚ) : ℝ)) :=
    (div_le_div_of_nonneg_left (mul_nonneg hsqnn hupos.le) (by positivity) (by linarith)).trans
      (div_le_div_of_nonneg_right hA (by positivity))
  have t2 : √(u : ℝ) / (4 * π) ≤ (s : ℝ) / (4 * ((piLo : ℚ) : ℝ)) :=
    (div_le_div_of_nonneg_left hsqnn (by positivity) (by linarith)).trans
      (div_le_div_of_nonneg_right hsqrt (by positivity))
  have key : (Nat.primeCounting u : ℝ) ≤ (u' : ℝ) := by
    have hp := primeCounting_le h hu1
    rw [Nat.floor_natCast] at hp
    have hc := (Rat.cast_le (K := ℝ)).mpr hK
    push_cast at hc
    linarith
  exact_mod_cast key

theorem liStepOK_sound {v v' : ℕ} (hc : liStepOK v v' = true) : v' ≤ liStep v := by
  simp only [liStepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hv, hL⟩, hK⟩ := hc
  set L : ℚ := roundDown (logLo v) with hLdef
  have hvq : (0 : ℚ) < v := by exact_mod_cast (by omega : 0 < v)
  have hvr : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  -- `L ≤ logLo v ≤ log v`
  have hLle : (L : ℝ) ≤ Real.log v := by
    have h1 : L ≤ logLo v := roundDown_le _
    have h2 := logLo_le hvq
    rw [Rat.cast_natCast] at h2
    have h3 : (L : ℝ) ≤ (logLo v : ℝ) := Rat.cast_le.mpr h1
    linarith
  have hlogL : (logLo L : ℝ) ≤ Real.log L := logLo_le hL
  have hlogloglog : Real.log L ≤ Real.log (Real.log v) := Real.log_le_log hLr hLle
  have hmono : liSeries (L : ℝ) ≤ liSeries (Real.log v) :=
    liSeries_monotoneOn (Set.mem_Ici.mpr hLr.le)
      (Set.mem_Ici.mpr (by linarith)) hLle
  have hpart := sum_range_le_liSeries hLr.le (numTerms L)
  have hli : ((liLower L : ℚ) : ℝ) ≤ li v := by
    rw [li_eq]
    unfold liLower
    push_cast
    rw [seriesState_snd]
    have hγ := eulerMascheroniConstant_gt
    linarith
  have hK' : ((v' : ℚ) : ℝ) ≤ ((liLower L : ℚ) : ℝ) := Rat.cast_le.mpr hK
  rw [Rat.cast_natCast] at hK'
  have hv1 : ¬ v ≤ 1 := by omega
  unfold liStep
  simp only [hv1, ↓reduceIte]
  exact Nat.le_floor (by linarith)

end A091984
