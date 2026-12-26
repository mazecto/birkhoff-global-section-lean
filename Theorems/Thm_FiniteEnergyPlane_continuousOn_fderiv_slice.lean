import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `W` is `C¹` on `I × ℂ` with `I` open, then `(t, z) ↦ D(W(t, ·))(z)` is continuous on
`I × ℂ`. -/
theorem continuousOn_fderiv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : ℝ × ℂ → F) (I : Set ℝ) (hI : IsOpen I) (hW : ContDiffOn ℝ 1 W (I ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × ℂ => fderiv ℝ (fun z => W (p.1, z)) p.2) (I ×ˢ Set.univ) := by
  sorry

end FiniteEnergyPlane
