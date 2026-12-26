import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On a strictly star-shaped level `S = H⁻¹(1)`, the radial projection `proj H` and the
symplectization coordinate `aCoord H` are `C^∞` on `V n \ {0}`. -/
theorem contDiffOn_proj_aCoord {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ContDiffOn ℝ ∞ (proj H) {0}ᶜ ∧ ContDiffOn ℝ ∞ (aCoord H) {0}ᶜ := by
  sorry

end FiniteEnergyPlane
