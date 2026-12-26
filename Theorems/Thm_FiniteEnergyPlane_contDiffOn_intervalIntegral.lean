import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

universe u

/-- If `F` is `C^l` on `O × ℝ` with `O` open, then `x ↦ ∫ t in a..b, F (x, t)` is `C^l` on `O`. -/
theorem contDiffOn_intervalIntegral {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {O : Set E} (hO : IsOpen O)
    {F : E × ℝ → G} (hF : ContDiffOn ℝ l F (O ×ˢ Set.univ)) (a b : ℝ) :
    ContDiffOn ℝ l (fun x => ∫ t in a..b, F (x, t)) O := by
  sorry

end FiniteEnergyPlane
