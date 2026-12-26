import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}`, `A` a smooth real-linear zeroth-order term and `f` a
smooth function on the closed unit disk `D`, and `p > 2`. If smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ φ(t)` are bounded in `L^p` and satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0`
(norms on the open disk), then a subsequence converges, uniformly on `D` and in `L^p`, to a smooth
solution `v` on `D` of `∂ₛv + i ∂ₜv + A v = f` with `v(e^{2πit}) ∈ ℝ φ(t)`. -/
theorem disk_riemannHilbert_exists_subseq_tendsto (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ)
    (hk : HasLoopWind φ k) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hB : ∃ B : ℝ≥0, ∀ n, eLpNorm (w n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ B)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
      TendstoUniformlyOn (fun i => w (ψ i)) v atTop (closedBall 0 1) ∧
      Tendsto (fun i => eLpNorm (fun ζ => w (ψ i) ζ - v ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  sorry

end FiniteEnergyPlane
