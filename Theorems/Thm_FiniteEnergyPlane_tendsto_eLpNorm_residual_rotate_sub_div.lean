import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `1 ≤ p < ∞`, `A` a `C¹` real-linear zeroth-order term and `f` a `C¹` function on the closed unit
disk `D`, and `v` continuous on `D`. Let `w_j` be `C¹` on `D` with `w_j → v` uniformly on `D`, and let
`α_j ≠ 0`, `α_j → 0`. Write `q_j = (e^{-ikα_j} w_j(e^{iα_j} ·) - w_j) / α_j`. Suppose
`‖∂ₛw_j + i ∂ₜw_j + A w_j - f‖_{L^p} / |α_j| → 0` and `‖q_j‖_{L^p}` is bounded (norms on the open disk). Then
`‖∂ₛq_j + i ∂ₜq_j + A q_j - F‖_{L^p} → 0`, where, with `Θg(z) = Dg(z)(iz)` (derivatives within `D`),
`F = Θf - i(k+1)(f - A v) - (ΘA) v - A(ik v)`. -/
theorem tendsto_eLpNorm_residual_rotate_sub_div (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ 1 A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (v : ℂ → ℂ) (hv : ContinuousOn v (closedBall 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ j, ContDiffOn ℝ 1 (w j) (closedBall 0 1))
    (hwv : TendstoUniformlyOn w v atTop (closedBall 0 1))
    (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0) (hα : Tendsto α atTop (𝓝 0))
    (hres : Tendsto (fun j => eLpNorm
      (fun ζ => ds (w j) ζ + Complex.I * dt (w j) ζ + A ζ (w j ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) / ENNReal.ofReal |α j|) atTop (𝓝 0))
    (B : ℝ≥0) (hB : ∀ j, eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        w j (Complex.exp ((α j : ℂ) * Complex.I) * z) - w j z) / (α j : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤ B) :
    Tendsto (fun j =>
      let q : ℂ → ℂ := fun z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        w j (Complex.exp ((α j : ℂ) * Complex.I) * z) - w j z) / (α j : ℂ)
      eLpNorm
        (fun ζ => ds q ζ + Complex.I * dt q ζ + A ζ (q ζ) -
          (fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
            Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
            fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
            A ζ (Complex.I * (k : ℂ) * v ζ))) (ENNReal.ofReal p)
          (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  sorry

end FiniteEnergyPlane
