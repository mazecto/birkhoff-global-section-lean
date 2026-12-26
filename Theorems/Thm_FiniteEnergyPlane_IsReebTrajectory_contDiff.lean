import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On a strictly star-shaped level `S = H⁻¹(1)`, every Reeb trajectory `y : ℝ → V n` is `C^∞`. -/
theorem IsReebTrajectory.contDiff {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H)
    {y : ℝ → V n} (hy : IsReebTrajectory H y) : ContDiff ℝ ∞ y := by
  sorry

end FiniteEnergyPlane
