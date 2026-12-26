import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On a strictly star-shaped level `S = H⁻¹(1)`, a Reeb trajectory `y` whose initial point
`y 0` does not lie on the periodic Reeb orbit `P` never meets `x(ℝ)`. -/
theorem IsReebTrajectory.apply_not_mem_range_of_apply_zero {n : ℕ} {H : V n → ℝ}
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) {y : ℝ → V n}
    (hy : IsReebTrajectory H y) (hy₀ : y 0 ∉ Set.range P.x) :
    ∀ t, y t ∉ Set.range P.x := by
  sorry

end FiniteEnergyPlane
