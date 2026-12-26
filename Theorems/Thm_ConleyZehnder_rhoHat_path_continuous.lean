import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- Along a continuous path of symplectic matrices, `t ↦ ρ̂(χ(t))` is continuous and takes
values in the unit circle. -/
theorem rhoHat_path_continuous {n : ℕ} (χ : C(unitInterval, Mat n))
    (hχ : ∀ t, IsSymplectic (χ t)) :
    Continuous (fun t => rhoHat (χ t)) ∧ ∀ t, ‖rhoHat (χ t)‖ = 1 := by sorry

end ConleyZehnder
