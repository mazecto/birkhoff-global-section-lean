import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `U` is `C¹` on `I × ℂ` (`I` open) and does not vanish there, then
`pageMap H U = proj H ∘ U` is `C¹` on `I × ℂ`. -/
theorem contDiffOn_pageMap (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (U : ℝ × ℂ → V 1) (I : Set ℝ) (hI : IsOpen I) (hU : ContDiffOn ℝ 1 U (I ×ˢ Set.univ))
    (hne : ∀ p ∈ I ×ˢ (Set.univ : Set ℂ), U p ≠ 0) :
    ContDiffOn ℝ 1 (pageMap H U) (I ×ˢ Set.univ) := by
  sorry

end FiniteEnergyPlane
