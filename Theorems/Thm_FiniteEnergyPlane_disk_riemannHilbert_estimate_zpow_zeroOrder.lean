import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `1 < p < ∞`, and `A` a continuous real-linear zeroth-order term on the closed unit disk `D`.
There is a constant `C` such that every `C¹` function `w` on `D` with `w(e^{2πit}) ∈ ℝ e^{2πikt}` and every
a.e.-strongly measurable `g` satisfy
`‖Dw‖_{L^p} ≤ C (‖∂ₛw + i ∂ₜw + A w - g‖_{L^p} + ‖g‖_{L^p} + ‖w‖_{L^p})` (norms on the open disk). -/
theorem disk_riemannHilbert_estimate_zpow_zeroOrder (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContinuousOn A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) →
      ∀ g : ℂ → ℂ, AEStronglyMeasurable g (volume.restrict (ball 0 1)) →
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun z => ds w z + Complex.I * dt w z + A z (w z) - g z) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) +
          eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
