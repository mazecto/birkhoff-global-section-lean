import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Fast finite-energy planes are invariant under translations in the `ℝ`-direction of the
symplectization: if `u` is a fast finite-energy plane (Hryniewicz, Definition 2.14), then so is
`c · u` for every `c : ℝ`. -/
theorem isFastPlane_shiftA (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (c : ℝ) : IsFastPlane H J (shiftA c u) := by
  sorry

end FiniteEnergyPlane
