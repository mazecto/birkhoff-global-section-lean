import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `1 ≤ p < ∞`, `α ≠ 0`, and `w` a `C¹` function on the closed unit disk. Then, with norms on the
open disk,
`‖(e^{-ikα} w(e^{iα} ·) - w) / α‖_{L^p} ≤ ‖Dw‖_{L^p} + |k| ‖w‖_{L^p}`. -/
theorem eLpNorm_rotate_sub_div_le (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) (α : ℝ) (hα : α ≠ 0) :
    eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        (‖(k : ℂ)‖₊ : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  sorry

end FiniteEnergyPlane
