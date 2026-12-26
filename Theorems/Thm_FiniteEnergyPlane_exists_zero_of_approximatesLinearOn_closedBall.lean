import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

namespace FiniteEnergyPlane

open Metric
open scoped NNReal

/-- A map that is close to an invertible linear map on a closed ball, with a small value at the center, has a zero in the ball, and the distance of any point of the ball to that zero is bounded by a constant times the size of the value of the map at the point. -/
theorem exists_zero_of_approximatesLinearOn_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E ≃L[ℝ] F) (c : ℝ≥0) (hc : c < ‖(M.symm : F →L[ℝ] E)‖₊⁻¹) (G : E → F) (r : ℝ)
    (hr : 0 ≤ r) (hG : ApproximatesLinearOn G (M : E →L[ℝ] F) (closedBall 0 r) c)
    (h0 : ‖G 0‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ : ℝ≥0) : ℝ) - c) * r) :
    ∃ p ∈ closedBall (0 : E) r, G p = 0 ∧ ∀ q ∈ closedBall (0 : E) r,
      ‖q - p‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ - c : ℝ≥0) : ℝ))⁻¹ * ‖G q‖ := by
  sorry

end FiniteEnergyPlane
