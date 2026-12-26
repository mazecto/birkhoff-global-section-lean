import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `τ` be smooth and nowhere zero on the closed unit disk with values in `ℂ²`, and `w` a smooth
`1`-periodic loop in `ℂ²` such that `t ↦ det(τ(e^{2πit}), w(t))` has winding number `0`. Then there is
`ν`, smooth on the closed disk, with `det(τ z, ν z) ≠ 0` on the closed disk and `ν(e^{2πit})` a real
multiple of `w(t)` for every `t`. Here `det(a, b) = a₁ b₂ - a₂ b₁`. -/
theorem exists_contDiffOn_closedBall_det_ne_zero_smul_boundary (τ : ℂ → ℂ × ℂ)
    (hτ : ContDiffOn ℝ ∞ τ (closedBall 0 1)) (hτ0 : ∀ z ∈ closedBall (0 : ℂ) 1, τ z ≠ 0)
    (w : ℝ → ℂ × ℂ) (hw : ContDiff ℝ ∞ w) (hwp : Function.Periodic w 1)
    (hwind : HasLoopWind
      (fun t => (τ (ccwLoop 1 t)).1 * (w t).2 - (τ (ccwLoop 1 t)).2 * (w t).1) 0) :
    ∃ ν : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ ν (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (τ z).1 * (ν z).2 - (τ z).2 * (ν z).1 ≠ 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, ν (ccwLoop 1 t) = r • w t := by
  sorry

end FiniteEnergyPlane
