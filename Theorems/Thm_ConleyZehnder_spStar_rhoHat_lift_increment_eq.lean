import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- Gutt §2, before Definition 7: for two paths in `Sp*` with the same endpoints, the
increments of continuous arguments of `ρ̂` along them coincide. -/
theorem spStar_rhoHat_lift_increment_eq {n : ℕ} (χ χ' : C(unitInterval, Mat n))
    (hχ : ∀ t, χ t ∈ SpStar n) (hχ' : ∀ t, χ' t ∈ SpStar n)
    (h0 : χ 0 = χ' 0) (h1 : χ 1 = χ' 1) (θ θ' : unitInterval → ℝ)
    (hθ : IsArgLift (fun t => rhoHat (χ t)) θ)
    (hθ' : IsArgLift (fun t => rhoHat (χ' t)) θ') :
    θ 1 - θ 0 = θ' 1 - θ' 0 := by sorry

end ConleyZehnder
