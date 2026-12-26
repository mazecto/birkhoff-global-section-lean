import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 12 and Proposition 16 (the `L^p` estimate up to the boundary, `1 < p < ∞`). Let
`φ` be a smooth loop in `ℂ \ {0}`. There is a constant `C` such that every `C¹` function `w` on the closed unit
disk with `w(e^{2πit}) ∈ ℝ φ(t)` satisfies
`‖Dw‖_{L^p(D)} ≤ C (‖∂ₛw + i ∂ₜw‖_{L^p(D)} + ‖w‖_{L^p(D)})`. -/
theorem disk_riemannHilbert_estimate (p : ℝ) (hp : 1 < p) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (k : ℤ) (hk : HasLoopWind φ k) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t) →
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun z => ds w z + Complex.I * dt w z) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) +
          eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
