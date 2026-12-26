import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- Gutt §2, before Definition 7: every `ψ ∈ SP(n)` has an extension `ψ̃` through `Sp*`
to `W⁺` or `W⁻`, and the degree `deg(ρ̂² ∘ ψ̃)` does not depend on the extension. -/
theorem czValue_existsUnique {n : ℕ} (ψ : C(unitInterval, Mat n)) (hψ : ψ ∈ SP n) :
    ∃! k : ℤ, IsCZValue ψ k := by sorry

end ConleyZehnder
