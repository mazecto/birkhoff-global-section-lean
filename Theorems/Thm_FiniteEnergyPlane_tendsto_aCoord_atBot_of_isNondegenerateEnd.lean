import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- At a negative nondegenerate end, the symplectization coordinate `aCoord ∘ u` tends to `-∞` at
the puncture. -/
theorem tendsto_aCoord_atBot_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ) (P : ReebOrbit H)
    (u : ℂ → V n) (z₀ : ℂ) (hnd : IsNondegenerateEnd H u (cylEndAt z₀) P (-1)) :
    Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z₀) atBot := by
  sorry

end FiniteEnergyPlane
