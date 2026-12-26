import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Slabs of the symplectization are compact. For a strictly star-shaped level `S = H⁻¹(1)` and
`A ∈ ℝ`, the set `{y ≠ 0 : |a(y)| ≤ A} ≅ [-A, A] × S` is a compact subset of `ℝ^{2n+2}`. -/
theorem isCompact_aCoord_slab {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (A : ℝ) :
    IsCompact {y : V n | y ≠ 0 ∧ |aCoord H y| ≤ A} := by
  sorry

end FiniteEnergyPlane
