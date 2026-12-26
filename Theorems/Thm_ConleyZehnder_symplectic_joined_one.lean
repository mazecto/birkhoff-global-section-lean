import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- The symplectic group `Sp(ℝ²ⁿ, Ω₀)` is path-connected: every symplectic matrix `A` is
joined to `Id` by a continuous path of symplectic matrices. -/
theorem symplectic_joined_one {n : ℕ} (A : Mat n) (hA : IsSymplectic A) :
    ∃ γ : C(unitInterval, Mat n), γ 0 = 1 ∧ γ 1 = A ∧ ∀ t, IsSymplectic (γ t) := by sorry

end ConleyZehnder
