import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For all slopes `a, b` there is a smooth weight with slope `a` on `(-∞, -1]` and slope `b` on
`[1, ∞)`. -/
theorem exists_isSlopeWeight (a b : ℝ) : ∃ χ : ℝ → ℝ, IsSlopeWeight χ a b := by
  sorry

end FiniteEnergyPlane
