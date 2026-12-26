import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The nondegeneracy of an end is invariant under translations in the `ℝ`-direction of the
symplectization: if `u` avoids `0` and `u` is asymptotic to `P` along the end `e` with sign `ε` in
the sense of Hryniewicz, Definition 2.9, then so is `c · u` for every `c : ℝ`. -/
theorem isNondegenerateEnd_shiftA {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : ℂ → V n) (hu : ∀ z, u z ≠ 0) (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε : ℝ)
    (h : IsNondegenerateEnd H u e P ε) (c : ℝ) :
    IsNondegenerateEnd H (shiftA c u) e P ε := by
  sorry

end FiniteEnergyPlane
