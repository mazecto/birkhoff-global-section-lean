import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `A` a smooth real-linear zeroth-order term on the closed unit disk `D`, `p > 2`
and `m ∈ ℕ`, and let `f` be `C^m` on `D` and smooth on the open disk. If smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ e^{2πikt}` satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open
disk) and converge uniformly on `D` to `v`, then `v` is `C^m` on `D`. -/
theorem disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (m : ℕ) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ m f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ContDiffOn ℝ m v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
