import Mathlib

namespace FiniteEnergyPlane

/-- Positivity of a bilinear pairing near a zero. Let `V : E → E` be differentiable at `x₀` with
`V x₀ = 0`, and let `β` be a continuous bilinear form with `κ ‖w‖² ≤ β w (DV(x₀) w)` for all `w`,
where `κ > 0`. Then there is `δ > 0` such that `β (x - x₀) (V x) > 0` whenever
`0 < ‖x - x₀‖ < δ`. -/
theorem exists_pos_bilin_apply_of_coercive_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : E → E) (x₀ : E) (hV : DifferentiableAt ℝ V x₀) (hV0 : V x₀ = 0)
    (β : E →L[ℝ] E →L[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hβ : ∀ w, κ * ‖w‖ ^ 2 ≤ β w (fderiv ℝ V x₀ w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < ‖x - x₀‖ → ‖x - x₀‖ < δ → 0 < β (x - x₀) (V x) := by
  sorry

end FiniteEnergyPlane
