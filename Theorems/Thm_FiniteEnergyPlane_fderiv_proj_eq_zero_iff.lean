import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- For `y ≠ 0`, the kernel of the derivative of `proj H` at `y` is the line spanned by `y`. -/
theorem fderiv_proj_eq_zero_iff {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (y : V n) (hy : y ≠ 0) (v : V n) :
    fderiv ℝ (proj H) y v = 0 ↔ ∃ c : ℝ, v = c • y := by
  sorry

end FiniteEnergyPlane
