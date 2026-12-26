import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `A` a smooth real-linear zeroth-order term on the closed unit disk `D`, `p > 2`,
and `f` a function that is `C¹` on `D` and smooth on the open disk. Let smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ e^{2πikt}` satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open
disk) and converge uniformly on `D` to `v`. Then for every `z ∈ D` the twisted angular derivative
`u(z) = d/dα|_{α=0} e^{-ikα} v(e^{iα} z)` exists, `u` is continuous on `D`, and `u` is the uniform
limit on `D` of smooth `w'_j` with `w'_j(e^{2πit}) ∈ ℝ e^{2πikt}` and
`‖∂ₛw'_j + i ∂ₜw'_j + A w'_j - F‖_{L^p} → 0`, where, with `Θg(z) = Dg(z)(iz)` (derivatives
within `D`),
`F = Θf - i(k+1)(f - A v) - (ΘA) v - A(ik v)`. -/
theorem disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ∃ u : ℂ → ℂ, ContinuousOn u (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt
        (fun α : ℝ => Complex.exp (-((k : ℂ) * α) * Complex.I) *
          v (Complex.exp ((α : ℂ) * Complex.I) * z)) (u z) 0) ∧
      ∃ w' : ℕ → ℂ → ℂ, (∀ j, ContDiffOn ℝ ∞ (w' j) (closedBall 0 1)) ∧
        (∀ j t, ∃ s : ℝ, w' j (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) ∧
        Tendsto (fun j => eLpNorm
          (fun ζ => ds (w' j) ζ + Complex.I * dt (w' j) ζ + A ζ (w' j ζ) -
            (fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
              Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
              fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
              A ζ (Complex.I * (k : ℂ) * v ζ))) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1))) atTop (𝓝 0) ∧
        TendstoUniformlyOn w' u atTop (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
