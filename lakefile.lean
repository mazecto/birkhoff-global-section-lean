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

/-- The statement of every theorem in the proof, stubbed with `sorry`. -/
lean_lib «Theorems» where
  globs := #[.submodules `Theorems]

/-- One proof per theorem, each a `theorem solution` checked against the stubs it imports. -/
@[default_target]
lean_lib «Solutions» where
  globs := #[.submodules `Solutions]
