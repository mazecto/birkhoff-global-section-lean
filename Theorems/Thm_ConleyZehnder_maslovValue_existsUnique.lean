import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- The Maslov index of a loop is well defined: every loop `φ` of symplectic
matrices at `Id` has a unique degree `deg(ρ̂ ∘ φ)`. -/
theorem maslovValue_existsUnique {n : ℕ} (φ : C(unitInterval, Mat n))
    (hφ : IsSymplecticLoop φ) : ∃! k : ℤ, IsMaslovValue φ k := by sorry

end ConleyZehnder
