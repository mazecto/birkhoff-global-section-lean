import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- At a removable puncture `0` of `u` on the punctured unit disc, the actions of the clockwise
circles of radius `ρ` tend to `0` as `ρ → 0⁺`. -/
theorem tendsto_loopAction_of_isRemovablePuncture {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hrem : IsRemovablePuncture H J u 0 1) :
    Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 0) := by
  sorry

end FiniteEnergyPlane
