module

public import A091984.Checkers
public import A091984.Orbit
public import A091984.SmallPi
public import A091984.OrbitData

@[expose] public section

/-!
# The two orbits of `10^88`

`piOrbit` (53 steps, the first `piEnvelopeSteps = 44` checked by `piStepOK` with `piSqrt`,
the rest by `primeCounting_small`) and `liOrbit` (54 steps, each checked by `liStepOK`).
-/

namespace A091984

open OMA.S_oeis_a091984

set_option maxRecDepth 10000 in
/-- The prime-counting envelope steps `j < 44`, each checked by `piStepOK`. -/
theorem piEnvelope_checked :
    (List.range piEnvelopeSteps).all (fun j =>
      piStepOK (piOrbit.getD j 0) (piSqrt.getD j 0) (piOrbit.getD (j + 1) 0)) = true := by
  decide +kernel

/-- The last nine steps of `piOrbit` are exact: `π` of `51640, 5285, …, 1` is `5285, …, 0`. -/
theorem piOrbit_tail (j : ℕ) (h44 : 44 ≤ j) (hj : j < 53) :
    Nat.primeCounting (piOrbit.getD j 0) ≤ piOrbit.getD (j + 1) 0 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := primeCounting_small
  interval_cases j
  · rw [show piOrbit.getD 44 0 = 51640 by decide +kernel, p1]; decide +kernel
  · rw [show piOrbit.getD 45 0 = 5285 by decide +kernel, p2]; decide +kernel
  · rw [show piOrbit.getD 46 0 = 701 by decide +kernel, p3]; decide +kernel
  · rw [show piOrbit.getD 47 0 = 126 by decide +kernel, p4]; decide +kernel
  · rw [show piOrbit.getD 48 0 = 30 by decide +kernel, p5]; decide +kernel
  · rw [show piOrbit.getD 49 0 = 10 by decide +kernel, p6]; decide +kernel
  · rw [show piOrbit.getD 50 0 = 4 by decide +kernel, p7]; decide +kernel
  · rw [show piOrbit.getD 51 0 = 2 by decide +kernel, p8]; decide +kernel
  · rw [show piOrbit.getD 52 0 = 1 by decide +kernel, p9]; decide +kernel

theorem pi_orbit (h : SchoenfeldPsi) : Nat.primeCounting^[53] (10 ^ 88) = 0 := by
  refine iterate_eq_zero_of_upper Nat.monotone_primeCounting (fun j => piOrbit.getD j 0)
    (by decide +kernel) (fun j hj => ?_) (by decide +kernel)
  rcases Nat.lt_or_ge j piEnvelopeSteps with hlt | hge
  · exact piStepOK_sound h (List.all_eq_true.1 piEnvelope_checked j (List.mem_range.2 hlt))
  · exact piOrbit_tail j hge hj

set_option maxRecDepth 10000 in
/-- The `liStep` envelope steps, each checked by `liStepOK`. -/
theorem liOrbit_checked :
    (List.range 54).all (fun j => liStepOK (liOrbit.getD j 0) (liOrbit.getD (j + 1) 0)) = true := by
  decide +kernel

theorem li_orbit : liStep^[54] (10 ^ 88) ≠ 0 :=
  iterate_ne_zero_of_lower liStep_mono (fun j => liOrbit.getD j 0)
    (by decide +kernel) (fun j hj => liStepOK_sound (List.all_eq_true.1 liOrbit_checked j
      (List.mem_range.2 hj))) (by decide +kernel)

end A091984
