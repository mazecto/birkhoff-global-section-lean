import Definitions.Def_DbarRegularity_Setting

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- The Lebesgue measure of the closed cube `∏ᵢ [aᵢ, aᵢ + s]` in `ℝ^d` is `s^d` (and `0` when
`s < 0` and `d ≥ 1`). -/
theorem volume_closedCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    volume (closedCube a s) = ENNReal.ofReal s ^ d := by sorry

end DbarRegularity
