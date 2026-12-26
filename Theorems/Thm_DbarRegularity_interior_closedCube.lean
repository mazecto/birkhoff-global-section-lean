import Definitions.Def_DbarRegularity_Setting

namespace DbarRegularity

open MeasureTheory

/-- The interior of the closed cube `∏ᵢ [aᵢ, aᵢ + s]` in `ℝ^d` is the open cube
`∏ᵢ (aᵢ, aᵢ + s)`. -/
theorem interior_closedCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    interior (closedCube a s) = {x | ∀ i, a i < x i ∧ x i < a i + s} := by sorry

end DbarRegularity
