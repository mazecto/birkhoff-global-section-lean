import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The complement of a `C¹` curve in a star-shaped level of dimension at least three is path connected. -/
theorem isPathConnected_energySurface_diff_range {n : ℕ} (hn : 1 ≤ n) (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : ℝ → V n) (hx : ContDiff ℝ 1 x)
    (hxS : ∀ t, x t ∈ energySurface H) :
    IsPathConnected (energySurface H \ Set.range x) := by
  sorry

end FiniteEnergyPlane
