import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A strictly star-shaped level `S = H⁻¹(1)` is compact. -/
theorem isCompact_energySurface {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    IsCompact (energySurface H) := by
  sorry

end FiniteEnergyPlane
