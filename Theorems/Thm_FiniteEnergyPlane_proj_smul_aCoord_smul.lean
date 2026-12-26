import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On a strictly star-shaped level, scaling `y ≠ 0` by `c > 0` leaves the radial projection
unchanged and shifts the symplectization coordinate by `log c / 2`. -/
theorem proj_smul_aCoord_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (y : V n) (hy : y ≠ 0) (c : ℝ) (hc : 0 < c) :
    proj H (c • y) = proj H y ∧ aCoord H (c • y) = aCoord H y + Real.log c / 2 := by
  sorry

end FiniteEnergyPlane
