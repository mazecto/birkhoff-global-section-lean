import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0`, `A` a smooth real-linear
zeroth-order term on the closed unit disk `D`, `z₁, …, z_k` distinct points of the open disk and
`p > 2`. There is a constant `C` such that for all `τ ∈ [0, 1]` and every smooth `w` on `D` with
`w(e^{2πit}) ∈ ℝ φ(t)`,
`‖w‖_{L^p} ≤ C (‖∂ₛw + i ∂ₜw + τ A w‖_{L^p} + Σⱼ |w(z_j)| + |w(1)|)`, norms on the open disk. -/
theorem disk_riemannHilbert_eLpNorm_le (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) →
      eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun ζ => ds w ζ + Complex.I * dt w ζ + τ • A ζ (w ζ)) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) + ∑ j, ‖w (z j)‖ₑ + ‖w (ccwLoop 1 0)‖ₑ) := by
  sorry

end FiniteEnergyPlane
