import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On a nonconstant finite-energy `J̃`-holomorphic plane, the `dλ`-density
`ω₀(∂ₛw, ∂ₜw)`, `w = proj ∘ u`, does not vanish identically on any nonempty open set. -/
theorem exists_dlambdaDensity_ne_zero_of_isOpen {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u)
    (hnc : ∃ z₁ z₂, u z₁ ≠ u z₂) (U : Set ℂ) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, dlambdaDensity H u z ≠ 0 := by
  sorry

end FiniteEnergyPlane
