import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The symplectization structure (Hryniewicz 2014, § 2.2; Hofer 1993, § 3). On `V n \ {0}` the
map `J̃` is a smooth almost complex structure, and it is invariant under the radial scaling
`y ↦ c y`, `c > 0` (the `ℝ`-action on `ℝ × S`). The radial projection to `S` and the coordinate
`a` are smooth on `V n \ {0}`, and `y = e^{2a(y)} proj(y)` with `proj(y) ∈ S`. -/
theorem jtilde_isAlmostComplexOn {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) :
    JHolomorphic.IsAlmostComplexOn (Jtilde H J) {y | y ≠ 0} ∧
      ContDiffOn ℝ ∞ (proj H) {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ (aCoord H) {y | y ≠ 0} ∧
      (∀ y : V n, y ≠ 0 → H (proj H y) = 1 ∧ y = Real.exp (2 * aCoord H y) • proj H y) ∧
      ∀ y : V n, y ≠ 0 → ∀ c : ℝ, 0 < c → Jtilde H J (c • y) = Jtilde H J y := by
  sorry

end FiniteEnergyPlane
