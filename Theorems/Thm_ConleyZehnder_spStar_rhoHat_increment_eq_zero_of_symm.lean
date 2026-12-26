import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

open Matrix

/-- Along a path in `Sp*` whose two endpoints are symmetric matrices, every continuous
argument of `ρ̂` has total increment zero. -/
theorem spStar_rhoHat_increment_eq_zero_of_symm {n : ℕ} (χ : C(unitInterval, Mat n))
    (hχ : ∀ t, χ t ∈ SpStar n) (h0 : (χ 0)ᵀ = χ 0) (h1 : (χ 1)ᵀ = χ 1)
    (θ : unitInterval → ℝ) (hθ : IsArgLift (fun t => rhoHat (χ t)) θ) :
    θ 1 - θ 0 = 0 := by sorry

end ConleyZehnder
