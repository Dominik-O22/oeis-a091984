module

public import A091984.Certificates

@[expose] public section

/-!
# OEIS A091984: the one-step gap fails at `n = 88`

From `10^88`, iterating `π` reaches `0` within 53 steps, while `liStep` is still nonzero after
54 steps. So no `k` has `π` first reaching `0` at step `k` and `liStep` at step `k + 1`.
-/

namespace A091984

open OMA.S_oeis_a091984

/-- The Left to Solve statement `OMA.S_oeis_a091984.main` is false, given Schoenfeld's bound. -/
theorem disproof (h : SchoenfeldPsi) : ¬ MainStatement := by
  intro hm
  obtain ⟨k, ⟨-, hk1⟩, ⟨hk2, -⟩⟩ := hm 88 (by norm_num)
  have hk : k ≤ 53 := by
    by_contra hlt
    exact hk1 53 (by omega) (pi_orbit h)
  apply li_orbit
  rw [show 54 = (54 - (k + 1)) + (k + 1) by omega, Function.iterate_add_apply, hk2]
  exact Function.iterate_fixed (by simp [liStep]) _

end A091984
