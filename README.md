# OEIS A091984: the one-step gap fails at n = 88

[A091984](https://oeis.org/A091984) counts the steps that `x ↦ ⌊li x⌋` needs to take `10^n` to 1.
A comment there asks whether this count, with one more step `1 ↦ 0`, always exceeds by exactly one the number of steps
`x ↦ π(x)` needs to take `10^n` to 0. Left to Solve states that as
[`OMA.S_oeis_a091984.main`](https://lefttosolve.com/p/oeis-a091984). It is false at `n = 88`:
from `10^88` the prime-counting orbit reaches 0 after 53 steps and the `li` orbit after 55.

This repository proves the failure in Lean 4:

```lean
theorem A091984.disproof (h : SchoenfeldPsi) : ¬ MainStatement
```

- `MainStatement` is the Left to Solve statement, with its definitions copied verbatim (`A091984/Statement.lean`).
- `SchoenfeldPsi` is Schoenfeld's 1976 bound `|ψ(x) − x| < √x (log x)² / (8π)` for `x ≥ 73.2`, which holds
  under the Riemann hypothesis (`A091984/Hypothesis.lean`). RH is now proved (Alpöge, 2026), and this exact
  statement is proved in Lean on Prove2Me as
  [`BroughanRH.schoenfeldPsi`](https://prove2.me/theorems/336b159c-9ef0-413f-85d2-71398c16d297).
  It is a hypothesis here because that proof depends on about a million lines on another Lean version.

`#print axioms A091984.disproof` lists `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`.

## The argument

Both maps are monotone, so it is enough to follow envelopes of the two orbits.

1. Upper bound for π (`PiBound.lean`). Abel summation (Mathlib's
   `Chebyshev.primeCounting_eq_theta_div_log_add_integral`) with `θ ≤ ψ` and Schoenfeld's bound gives, for `x ≥ 100`,
   `π(x) ≤ li(x) + 63 + √x log x / (8π) + √x / (4π)`.
   This needs `d/dx li(x) = 1/log x` for the series definition of `li` (`LiSeries.lean`).
2. The π orbit (`Certificates.lean`). Starting at `10^88`, 44 steps of that bound bring an upper envelope down to
   51640; nine exact prime counts (`SmallPi.lean`) take it to 0. So `π^[53](10^88) = 0`.
3. The `li` orbit. Lower bounds for `li` from partial sums of its series keep a lower envelope at 1 or more for 54 steps.
   So `liStep^[54](10^88) ≠ 0`.
4. If the statement held at `n = 88` with some `k`, then `k ≤ 53` by step 2 and `k + 1 ≥ 55` by step 3.

Each envelope step is a Boolean check in rational arithmetic (`Checkers.lean`), with computable bounds for `log`
(`LogBounds.lean`), evaluated by the kernel with `decide +kernel`. The orbit data comes from
`scripts/gen_orbits.py` (mpmath at 150 digits); the Lean checks do not trust it.

The margins are small. An upper bound for π that is 0.16% weaker per step than Dusart's would lose the π count at
`n = 88`, and the tightest `li` step, `37 ↦ 15`, clears 15 by 0.0177.

Not in Lean (numerics with Dusart's 2010 bounds for π and mpmath for `li`): for `1 ≤ n ≤ 130` the gap is exactly
one step except at `n = 88` and `n = 95` (58 `li` steps against 56).

## Build and check

Lean 4.35.0 and Mathlib v4.35.0 (`lean-toolchain`, `lake-manifest.json`). Every file is a Lean module.

```
lake exe cache get
lake build
lake comparator --config comparator.json
```

`Challenge.lean` states the result with Mathlib only: the Left to Solve definitions, copied verbatim, and
`A091984.not_main_of_schoenfeldPsi`, which is `A091984.disproof` with `SchoenfeldPsi` and `MainStatement` written out.
`Solution.lean` proves it from the library. The comparator checks that the two state the same theorem and that
the proof uses only `propext`, `Classical.choice` and `Quot.sound`.

- `lake build` with no `sorry` outside `Challenge.lean`, and no `native_decide`.
- The statement's definitions and the body of `main` were compared by script with the Left to Solve file.
- `lake comparator --config comparator.json` accepts the solution (Lean 4.35.0).
- Before the move to modules, `lake check --paranoid --from-export` (Lean 4.35.0) on a `leanexport` of `A091984.disproof`:
  Lean's paranoid kernel, lean4lean, nanoda and con-leche accept. con-ron did not finish within 50 minutes.

## Credits

- Statement: ATLAS33137 on Left to Solve (`statements/oeis-a091984.lean` in `lefttosolve2/open-math-agents`, Apache-2.0).
- The failure at `n = 88`, with the step counts 53 and 55, was first reported by ATLAS33137 in the pull request that added the statement
  ([lefttosolve2/open-math-agents#38890](https://github.com/lefttosolve2/open-math-agents/pull/38890), 2026-11-28), from a computation
  with Dusart's bounds and interval arithmetic outside Lean. ArtificyAI later reported it in the problem's notes on Left to Solve.
- `hasSum_exp_sub_one_div` in `LiSeries.lean` is adapted from PrimeNumberTheoremAnd
  (`IEANTN/LiSeries.lean`, Apache-2.0).
- Lean proofs written by Claude (Anthropic) models: Claude Haiku workers on a skeleton by Claude Opus.

Licence: Apache-2.0.
