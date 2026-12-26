import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The integrand of the `dλ`-energy of a finite-energy plane is continuous. -/
theorem continuous_dlambdaDensity {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u) :
    Continuous (dlambdaDensity H u) := by
  sorry

end FiniteEnergyPlane
