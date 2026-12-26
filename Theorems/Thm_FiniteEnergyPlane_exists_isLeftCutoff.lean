import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- There is a smooth cut-off equal to `1` on `(-∞, -1]` and to `0` on `[0, ∞)`. -/
theorem exists_isLeftCutoff : ∃ β : ℝ → ℝ, IsLeftCutoff β := by
  sorry

end FiniteEnergyPlane
