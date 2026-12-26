import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- At a point `z` of an open set `U` on which `u` avoids `0` and is `J̃`-holomorphic, the
`ξ`-component `π ∂ₛu(z)` is nonzero exactly when the `dλ`-density of `u` at `z` is positive. -/
theorem piDs_ne_zero_iff_dlambdaDensity_pos (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V 1) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) {z : ℂ} (hz : z ∈ U) :
    piDs H u z ≠ 0 ↔ 0 < dlambdaDensity H u z := by
  sorry

end FiniteEnergyPlane
