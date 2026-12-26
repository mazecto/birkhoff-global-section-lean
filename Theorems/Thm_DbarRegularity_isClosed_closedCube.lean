import Definitions.Def_DbarRegularity_Setting

namespace DbarRegularity

/-- The closed cube `∏ᵢ [aᵢ, aᵢ + s]` is a closed subset of `ℝ^d`. -/
theorem isClosed_closedCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IsClosed (closedCube a s) := by sorry

end DbarRegularity
