import Lake
open Lake DSL

package «birkhoff_retrograde» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

/-- Shared definitions. -/
lean_lib «Definitions» where
  globs := #[.submodules `Definitions]

/-- Every theorem in the proof, one per module, with its proof. -/
@[default_target]
lean_lib «Theorems» where
  globs := #[.submodules `Theorems]
