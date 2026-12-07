import Lake
open Lake DSL

package «a091984» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "v4.35.0"

@[default_target]
lean_lib «A091984» where

/-- Sutherland's proof that RH implies Schoenfeld's bound (schoenfeld-rh-lean, Apache-2.0), ported to Lean modules. -/
lean_lib SchoenfeldRH where
  globs := #[.andSubmodules `SchoenfeldRH]

/-- Files of PrimeNumberTheoremAnd vendored by schoenfeld-rh-lean (Apache-2.0), unchanged. -/
lean_lib PrimeNumberTheoremAnd where
  globs := #[.submodules `PrimeNumberTheoremAnd]
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Challenge where
  roots := #[`Challenge]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]
