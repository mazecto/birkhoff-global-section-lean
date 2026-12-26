import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The radial projection takes values in `S`. -/
theorem proj_mem_energySurface {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : proj H y ∈ energySurface H := by
  sorry

end FiniteEnergyPlane
