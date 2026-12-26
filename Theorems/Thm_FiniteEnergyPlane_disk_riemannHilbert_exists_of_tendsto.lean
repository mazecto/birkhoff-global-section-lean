import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ`, `A`, `z₁, …, z_k` and `p > 2` be as for the disk boundary value problem, `f` smooth on
the closed unit disk `D`, `c_j ∈ ℂ` and `r ∈ ℝ`. If smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ φ(t)` satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0`, `w_n(z_j) → c_j` and
`w_n(1) → r φ(0)`, then there is a smooth solution `w` on `D` of `∂ₛw + i ∂ₜw + A w = f` with
`w(e^{2πit}) ∈ ℝ φ(t)`, `w(z_j) = c_j` and `w(1) = r φ(0)`. -/
theorem disk_riemannHilbert_exists_of_tendsto (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (c : Fin k → ℂ) (r : ℝ) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (hzc : ∀ j, Tendsto (fun n => w n (z j)) atTop (𝓝 (c j)))
    (h1 : Tendsto (fun n => w n (ccwLoop 1 0)) atTop (𝓝 (r • φ 0))) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0 := by
  sorry

end FiniteEnergyPlane
