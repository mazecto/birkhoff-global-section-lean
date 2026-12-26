import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `A` be a smooth real-linear zeroth-order term and `f` a smooth function on the open unit
disk, and `p > 2`. If smooth `w_n` on the open disk satisfy
`‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open disk) and converge locally uniformly
on the open disk to `v`, then `v` is smooth on the open disk and `∂ₛv + i ∂ₜv + A v = f` there. -/
theorem disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (ball 0 1)) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (ball 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (ball 0 1))
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoLocallyUniformlyOn w v atTop (ball 0 1)) :
    ContDiffOn ℝ ∞ v (ball 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ := by
  sorry

end FiniteEnergyPlane
