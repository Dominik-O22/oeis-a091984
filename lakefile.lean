import Lake
open Lake DSL

package «a091984» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "v4.35.0"

@[default_target]
lean_lib «A091984» where
