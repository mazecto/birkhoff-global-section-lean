import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `α ∈ ℝ`, and `w` smooth on the closed unit disk `D` with `w(e^{2πit}) ∈ ℝ e^{2πikt}`.
Then `z ↦ (e^{-ikα} w(e^{iα} z) - w(z)) / α` is smooth on `D` and also takes `e^{2πit}` into
`ℝ e^{2πikt}`. -/
theorem contDiffOn_rotate_sub_div_and_boundary (k : ℤ) (α : ℝ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (hbd : ∀ t, ∃ s : ℝ, w (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) :
    ContDiffOn ℝ ∞ (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (closedBall 0 1) ∧
      ∀ t, ∃ s : ℝ, (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * ccwLoop 1 t) - w (ccwLoop 1 t)) / (α : ℂ) =
          s • ccwLoop 1 t ^ k := by
  sorry

end FiniteEnergyPlane
