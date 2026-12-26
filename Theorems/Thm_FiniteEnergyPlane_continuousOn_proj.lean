import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On a strictly star-shaped level `S = H⁻¹(1)`, the radial projection
`proj H : V n \ {0} → S`, `y ↦ r(y) y` with `r(y) > 0` the unique scalar with `H(r(y) y) = 1`,
is continuous on `V n \ {0}`. -/
theorem continuousOn_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ContinuousOn (proj H) {0}ᶜ := by
  sorry

end FiniteEnergyPlane
