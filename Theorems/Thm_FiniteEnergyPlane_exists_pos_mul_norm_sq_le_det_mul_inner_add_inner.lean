import Mathlib

namespace FiniteEnergyPlane

/-- A quadratic Lyapunov bound for a planar linear map with positive trace and determinant. If
`A : ℂ →L[ℝ] ℂ` has `tr A > 0` and `det A > 0`, then there is `κ > 0` with
`κ ‖w‖² ≤ det A · ⟪w, A w⟫ + ⟪A w, A (A w)⟫` for every `w` (real inner products). -/
theorem exists_pos_mul_norm_sq_le_det_mul_inner_add_inner (A : ℂ →L[ℝ] ℂ)
    (htr : 0 < LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ)) (hdet : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℂ, κ * ‖w‖ ^ 2 ≤
      LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * inner ℝ w (A w) + inner ℝ (A w) (A (A w)) := by
  sorry

end FiniteEnergyPlane
