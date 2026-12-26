import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The radial projection of a positive multiple of a point of `S` is that point. -/
theorem proj_smul_eq_of_mem_energySurface {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : x ∈ energySurface H) (r : ℝ) (hr : 0 < r) :
    proj H (r • x) = x := by
  sorry

end FiniteEnergyPlane
