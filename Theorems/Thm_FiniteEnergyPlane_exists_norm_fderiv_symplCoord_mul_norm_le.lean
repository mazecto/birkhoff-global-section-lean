import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The derivative of the symplectization coordinates `y ↦ (a, x)`, `y = e^{2a} x` with `x ∈ S`,
is `O(‖y‖⁻¹)` on `y ≠ 0`. -/
theorem exists_norm_fderiv_symplCoord_mul_norm_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ K : ℝ, ∀ y : V n, y ≠ 0 → ‖fderiv ℝ (fun z : V n => (aCoord H z, proj H z)) y‖ * ‖y‖ ≤ K := by
  sorry

end FiniteEnergyPlane
