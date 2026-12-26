import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Zeros of the `dλ`-density of a `J̃`-holomorphic curve on a connected open set with positive
`dλ`-energy are isolated. -/
theorem eventually_dlambdaDensity_ne_zero_of_isPreconnected (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u U) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u)
    (hpos : 0 < dlambdaEnergy H U u) (z : ℂ) (hz : z ∈ U) :
    ∀ᶠ w in 𝓝[≠] z, dlambdaDensity H u w ≠ 0 := by
  sorry

end FiniteEnergyPlane
