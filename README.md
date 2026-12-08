# OEIS A091984: under the Riemann hypothesis, the one-step gap fails at n = 88

[A091984](https://oeis.org/A091984) counts the steps that `x ↦ ⌊li x⌋` needs to take `10^n` to 1.
A comment there asks whether this count, with one more step `1 ↦ 0`, always exceeds by exactly one the number of steps
`x ↦ π(x)` needs to take `10^n` to 0. Left to Solve states that as
[`OMA.S_oeis_a091984.main`](https://lefttosolve.com/p/oeis-a091984). This repository proves in Lean 4 that the statement
fails at `n = 88` if the Riemann hypothesis holds:

```lean
theorem A091984.not_gap_88_of_riemannHypothesis (h : RiemannHypothesis) :
    ¬ ∃ k : ℕ, firstZero Nat.primeCounting (10 ^ 88) k ∧ firstZero liStep (10 ^ 88) (k + 1)
theorem A091984.primeCounting_iterate_53_of_riemannHypothesis (h : RiemannHypothesis) :
    Nat.primeCounting^[53] (10 ^ 88) = 0
theorem A091984.liStep_iterate_54_ne_zero : liStep^[54] (10 ^ 88) ≠ 0
theorem A091984.not_main_of_riemannHypothesis (h : RiemannHypothesis) :
    ¬ ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      firstZero Nat.primeCounting (10 ^ n) k ∧ firstZero liStep (10 ^ n) (k + 1)
```

So, under RH, from `10^88` the prime-counting orbit reaches 0 within 53 steps and the `li` orbit takes at least 55
(the `li` bound needs no hypothesis). The exact counts, 53 and 55, come from a computation outside Lean.

- The definitions of `li`, `liStep` and `firstZero` are the Left to Solve ones, copied verbatim (`Challenge.lean`,
  `A091984/Statement.lean`). `RiemannHypothesis` is Mathlib's.
- The hypothesis is used only through Schoenfeld's 1976 bound `|ψ(x) − x| < √x (log x)² / (8π)` for `x ≥ 73.2`.
  `A091984.not_main_of_schoenfeldPsi` assumes that bound instead. RH implies the bound by A. V. Sutherland's Lean proof
  [schoenfeld-rh-lean](https://github.com/AndrewVSutherland/schoenfeld-rh-lean), included in `SchoenfeldRH/` and
  `PrimeNumberTheoremAnd/` (see Credits).
- A Lean proof of RH itself is reported: Alpöge (with Claude), compact edition
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead10`, same Lean and Mathlib versions, theorem
  `riemannHypothesis : RiemannHypothesis` in `src/Main.lean`. A. V. Sutherland's
  [verification page](https://math.mit.edu/~drew/shortgrh/) reports that it depends only on `propext`,
  `Classical.choice` and `Quot.sound` and that `lake comparator` with all bundled external kernels accepts it.
  This repository has not checked that proof and does not use it, so its results stay conditional. (That proof is not
  written as Lean modules, which this repository's layout requires.)

`#print axioms` lists `propext`, `Classical.choice` and `Quot.sound` for every compared theorem. No `sorry`, no `native_decide`.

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

`Challenge.lean` states the results with Mathlib only: the Left to Solve definitions, copied verbatim, and
the five theorems above and `A091984.not_main_of_schoenfeldPsi` (`A091984.disproof` with `SchoenfeldPsi` and
`MainStatement` written out). `Solution.lean` proves them from the library. The comparator checks that the two state the same theorem and that
the proof uses only `propext`, `Classical.choice` and `Quot.sound`.

- `lake build` with no `sorry` outside `Challenge.lean`, and no `native_decide`.
- The statement's definitions and the body of `main` were compared by script with the Left to Solve file.
- `lake comparator --config comparator.json` accepts the solution (Lean 4.35.0).
- The files under `SchoenfeldRH/` are schoenfeld-rh-lean at commit `0e52d7b1` with a `module` header, `public import`
  and `@[expose] public section` added and nothing else changed. The files under `PrimeNumberTheoremAnd/` are unchanged.
- Before the move to modules, `lake check --paranoid --from-export` (Lean 4.35.0) on a `leanexport` of `A091984.disproof`:
  Lean's paranoid kernel, lean4lean, nanoda and con-leche accept. con-ron did not finish within 50 minutes.

## Credits

- Statement: ATLAS33137 on Left to Solve (`statements/oeis-a091984.lean` in `lefttosolve2/open-math-agents`, Apache-2.0).
- The failure at `n = 88`, with the step counts 53 and 55, was first reported by ATLAS33137 in the pull request that added the statement
  ([lefttosolve2/open-math-agents#38890](https://github.com/lefttosolve2/open-math-agents/pull/38890), 2026-11-28), from a computation
  with Dusart's bounds and interval arithmetic outside Lean. ArtificyAI later reported it in the problem's notes on Left to Solve.
- `hasSum_exp_sub_one_div` in `LiSeries.lean` is adapted from PrimeNumberTheoremAnd
  (`IEANTN/LiSeries.lean`, Apache-2.0).
- `SchoenfeldRH/`: A. V. Sutherland, [schoenfeld-rh-lean](https://github.com/AndrewVSutherland/schoenfeld-rh-lean)
  at `0e52d7b1a83fb548f6395546828a923a2e3d9627` (Apache-2.0; `SchoenfeldRH/LICENSE`, `SchoenfeldRH/NOTICE.upstream`).
  It includes `SchoenfeldRH/Converse/PsiBigO.lean` from [AIOvernight/rh-prime-error](https://github.com/AIOvernight/rh-prime-error)
  and the `PrimeNumberTheoremAnd/` files from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
  both Apache-2.0 (`SchoenfeldRH/THIRD_PARTY.upstream.md`).
- Lean proofs in `A091984/` written by Claude (Anthropic) models: Claude Haiku workers on a skeleton by Claude Opus.

Licence: Apache-2.0.
