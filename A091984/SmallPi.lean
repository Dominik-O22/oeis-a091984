module

public import Mathlib

@[expose] public section

/-!
# Exact prime counts at the bottom of the orbit

The prime-counting orbit of `10^88` reaches `51640` or less after 44 steps (`OrbitData.lean`);
from there it is computed exactly. These must be kernel-checked (no `native_decide`).

`Nat.Prime` is too slow to decide in the kernel at `5285`, so the counts go through `isPrimeFast`,
a trial division by the primes up to `301`. It agrees with `Nat.Prime` below `90000`, since a
composite has a prime factor at most `√p < 300`.
-/

namespace A091984

/-- The primes below `302`. -/
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

/-- `passesTrial p L` is true iff no `d ∈ L` with `d * d ≤ p` divides `p`. -/
def passesTrial (p : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (decide (p < d * d) || p % d != 0) && passesTrial p ds

/-- Primality by trial division by `smallPrimes`; exact for `p < 90000`. -/
def isPrimeFast (p : ℕ) : Bool := decide (2 ≤ p) && passesTrial p smallPrimes

theorem passesTrial_iff (p : ℕ) (L : List ℕ) :
    passesTrial p L = true ↔ ∀ d ∈ L, p < d * d ∨ p % d ≠ 0 := by
  induction L with
  | nil => simp [passesTrial]
  | cons d ds ih => simp [passesTrial, ih]

theorem smallPrimes_complete : ∀ q < 302, q.Prime → q ∈ smallPrimes := by
  decide +kernel

theorem smallPrimes_two_le : ∀ d ∈ smallPrimes, 2 ≤ d := by
  decide +kernel

/-- For `p < 90000`, `isPrimeFast` agrees with `Nat.Prime`. -/
theorem isPrimeFast_eq_prime {p : ℕ} (hp : p < 90000) : isPrimeFast p = true ↔ p.Prime := by
  unfold isPrimeFast
  by_cases h2 : 2 ≤ p
  · by_cases hpr : p.Prime
    · have hb : passesTrial p smallPrimes = true := by
        rw [passesTrial_iff]
        intro d hd
        by_contra hne
        simp only [not_or, not_lt, not_not] at hne
        obtain ⟨hle, hmod⟩ := hne
        have hd2 := smallPrimes_two_le d hd
        have h := hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
        have hlt : d < p := by nlinarith
        omega
      simp [h2, hb, hpr]
    · have hb : passesTrial p smallPrimes = false := by
        by_contra hne
        have ht : passesTrial p smallPrimes = true := by simpa using hne
        have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hpr
        have hprime : p.minFac.Prime := Nat.minFac_prime (show p ≠ 1 by omega)
        have hle : p.minFac < 302 := by nlinarith
        have hmem := smallPrimes_complete _ hle hprime
        rcases (passesTrial_iff p smallPrimes).1 ht p.minFac hmem with h1 | h1
        · nlinarith
        · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
      simp [h2, hb, hpr]
  · have hpr : ¬ p.Prime := fun h => h2 h.two_le
    simp [h2, hpr]

/-- Prime counting through `isPrimeFast`, for `n < 90000`. -/
theorem primeCounting_eq_fast {n : ℕ} (hn : n < 90000) :
    Nat.primeCounting n = Nat.count (fun p => isPrimeFast p = true) (n + 1) := by
  show Nat.count Nat.Prime (n + 1) = Nat.count (fun p => isPrimeFast p = true) (n + 1)
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_range] at hp
  exact (isPrimeFast_eq_prime (by omega)).symm

/-- `count_add_chunk a b c h`: a count over `[a, a + b)` of value `c` (given by `h`) adds `c` to the count below `a`. -/
theorem count_add_chunk (a b c : ℕ)
    (h : Nat.count (fun k => isPrimeFast (a + k) = true) b = c) :
    Nat.count (fun p => isPrimeFast p = true) (a + b) = Nat.count (fun p => isPrimeFast p = true) a + c := by
  rw [Nat.count_add, h]

/-! Chunk counts: each `decide +kernel` covers at most 2000 numbers. -/

theorem chunk_0 : Nat.count (fun k => isPrimeFast (0 + k) = true) 2000 = 303 := by
  decide +kernel

theorem chunk_2000 : Nat.count (fun k => isPrimeFast (2000 + k) = true) 2000 = 247 := by
  decide +kernel

theorem chunk_4000 : Nat.count (fun k => isPrimeFast (4000 + k) = true) 2000 = 233 := by
  decide +kernel

theorem chunk_6000 : Nat.count (fun k => isPrimeFast (6000 + k) = true) 2000 = 224 := by
  decide +kernel

theorem chunk_8000 : Nat.count (fun k => isPrimeFast (8000 + k) = true) 2000 = 222 := by
  decide +kernel

theorem chunk_10000 : Nat.count (fun k => isPrimeFast (10000 + k) = true) 2000 = 209 := by
  decide +kernel

theorem chunk_12000 : Nat.count (fun k => isPrimeFast (12000 + k) = true) 2000 = 214 := by
  decide +kernel

theorem chunk_14000 : Nat.count (fun k => isPrimeFast (14000 + k) = true) 2000 = 210 := by
  decide +kernel

theorem chunk_16000 : Nat.count (fun k => isPrimeFast (16000 + k) = true) 2000 = 202 := by
  decide +kernel

theorem chunk_18000 : Nat.count (fun k => isPrimeFast (18000 + k) = true) 2000 = 198 := by
  decide +kernel

theorem chunk_20000 : Nat.count (fun k => isPrimeFast (20000 + k) = true) 2000 = 202 := by
  decide +kernel

theorem chunk_22000 : Nat.count (fun k => isPrimeFast (22000 + k) = true) 2000 = 204 := by
  decide +kernel

theorem chunk_24000 : Nat.count (fun k => isPrimeFast (24000 + k) = true) 2000 = 192 := by
  decide +kernel

theorem chunk_26000 : Nat.count (fun k => isPrimeFast (26000 + k) = true) 2000 = 195 := by
  decide +kernel

theorem chunk_28000 : Nat.count (fun k => isPrimeFast (28000 + k) = true) 2000 = 190 := by
  decide +kernel

theorem chunk_30000 : Nat.count (fun k => isPrimeFast (30000 + k) = true) 2000 = 187 := by
  decide +kernel

theorem chunk_32000 : Nat.count (fun k => isPrimeFast (32000 + k) = true) 2000 = 206 := by
  decide +kernel

theorem chunk_34000 : Nat.count (fun k => isPrimeFast (34000 + k) = true) 2000 = 186 := by
  decide +kernel

theorem chunk_36000 : Nat.count (fun k => isPrimeFast (36000 + k) = true) 2000 = 193 := by
  decide +kernel

theorem chunk_38000 : Nat.count (fun k => isPrimeFast (38000 + k) = true) 2000 = 186 := by
  decide +kernel

theorem chunk_40000 : Nat.count (fun k => isPrimeFast (40000 + k) = true) 2000 = 189 := by
  decide +kernel

theorem chunk_42000 : Nat.count (fun k => isPrimeFast (42000 + k) = true) 2000 = 187 := by
  decide +kernel

theorem chunk_44000 : Nat.count (fun k => isPrimeFast (44000 + k) = true) 2000 = 182 := by
  decide +kernel

theorem chunk_46000 : Nat.count (fun k => isPrimeFast (46000 + k) = true) 2000 = 185 := by
  decide +kernel

theorem chunk_48000 : Nat.count (fun k => isPrimeFast (48000 + k) = true) 2000 = 187 := by
  decide +kernel

theorem chunk_50000 : Nat.count (fun k => isPrimeFast (50000 + k) = true) 1641 = 152 := by
  decide +kernel

theorem chunk_4000_1286 : Nat.count (fun k => isPrimeFast (4000 + k) = true) 1286 = 151 := by
  decide +kernel

theorem count_51640 : Nat.count (fun p => isPrimeFast p = true) (51640 + 1) = 5285 := by
  have hz : Nat.count (fun p => isPrimeFast p = true) 0 = 0 := Nat.count_zero _
  have h0 : Nat.count (fun p => isPrimeFast p = true) 2000 = Nat.count (fun p => isPrimeFast p = true) 0 + 303 := count_add_chunk 0 2000 _ chunk_0
  have h2000 : Nat.count (fun p => isPrimeFast p = true) 4000 = Nat.count (fun p => isPrimeFast p = true) 2000 + 247 := count_add_chunk 2000 2000 _ chunk_2000
  have h4000 : Nat.count (fun p => isPrimeFast p = true) 6000 = Nat.count (fun p => isPrimeFast p = true) 4000 + 233 := count_add_chunk 4000 2000 _ chunk_4000
  have h6000 : Nat.count (fun p => isPrimeFast p = true) 8000 = Nat.count (fun p => isPrimeFast p = true) 6000 + 224 := count_add_chunk 6000 2000 _ chunk_6000
  have h8000 : Nat.count (fun p => isPrimeFast p = true) 10000 = Nat.count (fun p => isPrimeFast p = true) 8000 + 222 := count_add_chunk 8000 2000 _ chunk_8000
  have h10000 : Nat.count (fun p => isPrimeFast p = true) 12000 = Nat.count (fun p => isPrimeFast p = true) 10000 + 209 := count_add_chunk 10000 2000 _ chunk_10000
  have h12000 : Nat.count (fun p => isPrimeFast p = true) 14000 = Nat.count (fun p => isPrimeFast p = true) 12000 + 214 := count_add_chunk 12000 2000 _ chunk_12000
  have h14000 : Nat.count (fun p => isPrimeFast p = true) 16000 = Nat.count (fun p => isPrimeFast p = true) 14000 + 210 := count_add_chunk 14000 2000 _ chunk_14000
  have h16000 : Nat.count (fun p => isPrimeFast p = true) 18000 = Nat.count (fun p => isPrimeFast p = true) 16000 + 202 := count_add_chunk 16000 2000 _ chunk_16000
  have h18000 : Nat.count (fun p => isPrimeFast p = true) 20000 = Nat.count (fun p => isPrimeFast p = true) 18000 + 198 := count_add_chunk 18000 2000 _ chunk_18000
  have h20000 : Nat.count (fun p => isPrimeFast p = true) 22000 = Nat.count (fun p => isPrimeFast p = true) 20000 + 202 := count_add_chunk 20000 2000 _ chunk_20000
  have h22000 : Nat.count (fun p => isPrimeFast p = true) 24000 = Nat.count (fun p => isPrimeFast p = true) 22000 + 204 := count_add_chunk 22000 2000 _ chunk_22000
  have h24000 : Nat.count (fun p => isPrimeFast p = true) 26000 = Nat.count (fun p => isPrimeFast p = true) 24000 + 192 := count_add_chunk 24000 2000 _ chunk_24000
  have h26000 : Nat.count (fun p => isPrimeFast p = true) 28000 = Nat.count (fun p => isPrimeFast p = true) 26000 + 195 := count_add_chunk 26000 2000 _ chunk_26000
  have h28000 : Nat.count (fun p => isPrimeFast p = true) 30000 = Nat.count (fun p => isPrimeFast p = true) 28000 + 190 := count_add_chunk 28000 2000 _ chunk_28000
  have h30000 : Nat.count (fun p => isPrimeFast p = true) 32000 = Nat.count (fun p => isPrimeFast p = true) 30000 + 187 := count_add_chunk 30000 2000 _ chunk_30000
  have h32000 : Nat.count (fun p => isPrimeFast p = true) 34000 = Nat.count (fun p => isPrimeFast p = true) 32000 + 206 := count_add_chunk 32000 2000 _ chunk_32000
  have h34000 : Nat.count (fun p => isPrimeFast p = true) 36000 = Nat.count (fun p => isPrimeFast p = true) 34000 + 186 := count_add_chunk 34000 2000 _ chunk_34000
  have h36000 : Nat.count (fun p => isPrimeFast p = true) 38000 = Nat.count (fun p => isPrimeFast p = true) 36000 + 193 := count_add_chunk 36000 2000 _ chunk_36000
  have h38000 : Nat.count (fun p => isPrimeFast p = true) 40000 = Nat.count (fun p => isPrimeFast p = true) 38000 + 186 := count_add_chunk 38000 2000 _ chunk_38000
  have h40000 : Nat.count (fun p => isPrimeFast p = true) 42000 = Nat.count (fun p => isPrimeFast p = true) 40000 + 189 := count_add_chunk 40000 2000 _ chunk_40000
  have h42000 : Nat.count (fun p => isPrimeFast p = true) 44000 = Nat.count (fun p => isPrimeFast p = true) 42000 + 187 := count_add_chunk 42000 2000 _ chunk_42000
  have h44000 : Nat.count (fun p => isPrimeFast p = true) 46000 = Nat.count (fun p => isPrimeFast p = true) 44000 + 182 := count_add_chunk 44000 2000 _ chunk_44000
  have h46000 : Nat.count (fun p => isPrimeFast p = true) 48000 = Nat.count (fun p => isPrimeFast p = true) 46000 + 185 := count_add_chunk 46000 2000 _ chunk_46000
  have h48000 : Nat.count (fun p => isPrimeFast p = true) 50000 = Nat.count (fun p => isPrimeFast p = true) 48000 + 187 := count_add_chunk 48000 2000 _ chunk_48000
  have h50000 : Nat.count (fun p => isPrimeFast p = true) 51641 = Nat.count (fun p => isPrimeFast p = true) 50000 + 152 := count_add_chunk 50000 1641 _ chunk_50000
  show Nat.count (fun p => isPrimeFast p = true) 51641 = 5285
  omega

theorem count_5285 : Nat.count (fun p => isPrimeFast p = true) (5285 + 1) = 701 := by
  have hz : Nat.count (fun p => isPrimeFast p = true) 0 = 0 := Nat.count_zero _
  have h0 : Nat.count (fun p => isPrimeFast p = true) 2000 = Nat.count (fun p => isPrimeFast p = true) 0 + 303 := count_add_chunk 0 2000 _ chunk_0
  have h2000 : Nat.count (fun p => isPrimeFast p = true) 4000 = Nat.count (fun p => isPrimeFast p = true) 2000 + 247 := count_add_chunk 2000 2000 _ chunk_2000
  have h4000 : Nat.count (fun p => isPrimeFast p = true) 5286 = Nat.count (fun p => isPrimeFast p = true) 4000 + 151 := count_add_chunk 4000 1286 _ chunk_4000_1286
  show Nat.count (fun p => isPrimeFast p = true) 5286 = 701
  omega

theorem count_701 : Nat.count (fun p => isPrimeFast p = true) (701 + 1) = 126 := by
  decide +kernel

theorem count_126 : Nat.count (fun p => isPrimeFast p = true) (126 + 1) = 30 := by
  decide +kernel

theorem count_30 : Nat.count (fun p => isPrimeFast p = true) (30 + 1) = 10 := by
  decide +kernel

theorem count_10 : Nat.count (fun p => isPrimeFast p = true) (10 + 1) = 4 := by
  decide +kernel

theorem count_4 : Nat.count (fun p => isPrimeFast p = true) (4 + 1) = 2 := by
  decide +kernel

theorem count_2 : Nat.count (fun p => isPrimeFast p = true) (2 + 1) = 1 := by
  decide +kernel

theorem count_1 : Nat.count (fun p => isPrimeFast p = true) (1 + 1) = 0 := by
  decide +kernel

theorem primeCounting_small :
    Nat.primeCounting 51640 = 5285 ∧ Nat.primeCounting 5285 = 701 ∧
      Nat.primeCounting 701 = 126 ∧ Nat.primeCounting 126 = 30 ∧ Nat.primeCounting 30 = 10 ∧
      Nat.primeCounting 10 = 4 ∧ Nat.primeCounting 4 = 2 ∧ Nat.primeCounting 2 = 1 ∧
      Nat.primeCounting 1 = 0 :=
  ⟨(primeCounting_eq_fast (by norm_num)).trans count_51640,
    (primeCounting_eq_fast (by norm_num)).trans count_5285,
    (primeCounting_eq_fast (by norm_num)).trans count_701,
    (primeCounting_eq_fast (by norm_num)).trans count_126,
    (primeCounting_eq_fast (by norm_num)).trans count_30,
    (primeCounting_eq_fast (by norm_num)).trans count_10,
    (primeCounting_eq_fast (by norm_num)).trans count_4,
    (primeCounting_eq_fast (by norm_num)).trans count_2,
    (primeCounting_eq_fast (by norm_num)).trans count_1⟩

end A091984
