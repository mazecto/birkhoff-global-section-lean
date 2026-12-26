import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer 1993, Corollary 29 (p. 536); Hryniewicz 2014, Corollary 2.19. A nonconstant
finite-energy `J̃`-holomorphic plane has positive `dλ`-energy. -/
theorem dlambdaEnergy_pos_of_plane {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (hnc : ∃ z₁ z₂, u z₁ ≠ u z₂) :
    0 < dlambdaEnergy H Set.univ u := by
  sorry

end FiniteEnergyPlane
