import Definitions.Def_DbarRegularity_Setting
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace DbarRegularity

open MeasureTheory Set

/-- The boundary `Q \ interior Q` of a closed cube `Q = ∏ᵢ [aᵢ, aᵢ + s]` in `ℝ^d` is a Lebesgue
null set. -/
theorem volume_closedCube_diff_interior {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    volume (closedCube a s \ interior (closedCube a s)) = 0 := by sorry

end DbarRegularity
