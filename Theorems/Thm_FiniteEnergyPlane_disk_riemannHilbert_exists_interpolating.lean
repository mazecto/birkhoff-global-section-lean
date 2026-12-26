import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0` and `A` a smooth real-linear
zeroth-order term on the closed unit disk `D`. For every smooth `f` on `D`, every `k` distinct
points `z₁, …, z_k` of the open disk, all values `c₁, …, c_k ∈ ℂ` and every `r ∈ ℝ`, there is a
smooth solution `w` on `D` of `∂ₛw + i ∂ₜw + A w = f` with `w(e^{2πit}) ∈ ℝ φ(t)` such that
`w(z_j) = c_j` for all `j` and `w(1) = r φ(0)`. -/
theorem disk_riemannHilbert_exists_interpolating (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (z : Fin k → ℂ) (hz : Function.Injective z) (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1)
    (c : Fin k → ℂ) (r : ℝ) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds w ζ + Complex.I * dt w ζ + A ζ (w ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, w (z j) = c j) ∧ w (ccwLoop 1 0) = r • φ 0 := by
  sorry

end FiniteEnergyPlane
