import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology JHolomorphic
open scoped ContDiff ENNReal NNReal Real

/-- Let `A` be a continuous real-linear zeroth-order term and `f` a continuous function on the
open unit disk, and `p > 2`. If `C¹` maps `w_n` on the open disk satisfy
`‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open disk) and converge locally uniformly
on the open disk to `v`, then for every `r < 1` the limit `v` has weak partial derivatives
`vₛ, vₜ ∈ L^p` on the disk `|z| < r`, and `vₛ + i vₜ + A v = f` almost everywhere there. -/
theorem disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContinuousOn A (ball 0 1)) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContinuousOn f (ball 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) (ball 0 1))
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoLocallyUniformlyOn w v atTop (ball 0 1)) (r : ℝ) (hr : r < 1) :
    ∃ vs vt : ℂ → ℂ, HasWeakPartialsOn (ball 0 r) v vs vt ∧
      MemLp vs (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      MemLp vt (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      ∀ᵐ ζ ∂(volume.restrict (ball 0 r)), vs ζ + Complex.I * vt ζ + A ζ (v ζ) = f ζ := by
  sorry

end FiniteEnergyPlane
