import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `Γ` be a nonempty finite subset of the open unit disk and `τ` a smooth nowhere zero map from
the closed unit disk minus `Γ` to `ℂ²`, with `Re((z - w) τ₁(z)) > 0` near each `w ∈ Γ`. Let `v` be a
smooth `1`-periodic loop in `ℂ²` with `det(τ(e^{2πit}), v(t)) ≠ 0` for all `t`; here
`det(a, b) = a₁ b₂ - a₂ b₁`. Then there is a smooth `ν` on the closed disk minus `Γ` with `det(τ, ν) ≠ 0`
everywhere, `ν(e^{2πit}) = v(t)`, and near each `w ∈ Γ`
`ν(z) = (0, g(z) ((z - w)/|z - w|)^m)` for some integer `m` and some `g` smooth near `w`, `g(w) ≠ 0`. -/
theorem exists_contDiffOn_det_ne_zero_closedBall_diff (Γ : Finset ℂ)
    (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (hne : Γ.Nonempty) (τ : ℂ → ℂ × ℂ)
    (hτ : ContDiffOn ℝ ∞ τ (closedBall 0 1 \ (Γ : Set ℂ)))
    (hτ0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), τ z ≠ 0)
    (hend : ∀ w ∈ Γ, ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r → 0 < ((z - w) * (τ z).1).re)
    (v : ℝ → ℂ × ℂ) (hv : ContDiff ℝ ∞ v) (hvp : Function.Periodic v 1)
    (hdet : ∀ t : ℝ, (τ (ccwLoop 1 t)).1 * (v t).2 - (τ (ccwLoop 1 t)).2 * (v t).1 ≠ 0) :
    ∃ ν : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ ν (closedBall 0 1 \ (Γ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), (τ z).1 * (ν z).2 - (τ z).2 * (ν z).1 ≠ 0) ∧
      (∀ t : ℝ, ν (ccwLoop 1 t) = v t) ∧
      ∀ w ∈ Γ, ∃ (m : ℤ) (g : ℂ → ℂ) (r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g (ball w r) ∧ g w ≠ 0 ∧
        ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
          ν z = (0, g z * ((z - w) / (‖z - w‖ : ℂ)) ^ m) := by
  sorry

end FiniteEnergyPlane
