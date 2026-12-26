import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `u` is smooth and nonvanishing on an open set `U ⊆ ℂ`, then the `ξ`-component
`π ∂ₛ(proj ∘ u)` in the global frame of `ξ`, `piDs H u`, is continuous on `U`. -/
theorem continuousOn_piDs (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (U : Set ℂ)
    (hU : IsOpen U) (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u U) (hu0 : ∀ z ∈ U, u z ≠ 0) :
    ContinuousOn (piDs H u) U := by
  sorry

end FiniteEnergyPlane
