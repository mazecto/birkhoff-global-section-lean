import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Periods of Reeb orbits on a strictly star-shaped level are bounded away from `0`: there is
`T₀ > 0` with `T₀ ≤ T` for every periodic Reeb orbit `(x, T)` on `S`. -/
theorem exists_period_lower_bound {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ P : ReebOrbit H, T₀ ≤ P.T := by
  sorry

end FiniteEnergyPlane
