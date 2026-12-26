import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The positive `dλ₀`-area of a `C¹` map on the unit disk is finite. -/
theorem diskArea_lt_top (e : ℂ → V 1) (he : ContDiff ℝ 1 e) : diskArea e < ⊤ := by
  sorry

end FiniteEnergyPlane
