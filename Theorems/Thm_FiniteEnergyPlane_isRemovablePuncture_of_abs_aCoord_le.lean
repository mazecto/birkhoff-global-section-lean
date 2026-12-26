import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A puncture near which the symplectization coordinate `a` stays bounded is removable. -/
theorem isRemovablePuncture_of_abs_aCoord_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u)
    (hA : ∃ r : ℝ, 0 < r ∧ ∃ A : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → |aCoord H (u z)| ≤ A) :
    IsRemovablePuncture H J u 0 1 := by
  sorry

end FiniteEnergyPlane
