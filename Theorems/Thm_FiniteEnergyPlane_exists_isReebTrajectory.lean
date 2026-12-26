import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Through every point of a strictly star-shaped level `S = H⁻¹(1)` there is a Reeb trajectory
defined for all times. -/
theorem exists_isReebTrajectory {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (q : V n) (hq : q ∈ energySurface H) : ∃ y : ℝ → V n, IsReebTrajectory H y ∧ y 0 = q := by
  sorry

end FiniteEnergyPlane
