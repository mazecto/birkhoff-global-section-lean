import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The Hofer energy of a nonconstant finite-energy `J̃`-holomorphic plane equals its `dλ`-energy. -/
theorem energy_univ_eq_dlambdaEnergy_of_plane {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u)
    (hnc : ∃ z₁ z₂, u z₁ ≠ u z₂) :
    energy H Set.univ u = dlambdaEnergy H Set.univ u := by
  sorry

end FiniteEnergyPlane
