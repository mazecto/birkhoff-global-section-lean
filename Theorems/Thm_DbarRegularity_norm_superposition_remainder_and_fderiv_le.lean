import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open Metric

/-- Pointwise bound for the second-order remainder of a superposition operator and its derivative.
Let `U ⊆ ℂ` be open and `Ω = U × B_X(0, ρ)`; let `f` be `C³` on `Ω` with derivatives of order `≤ 3`
bounded by `M`, `f₀` be `C²` on `Ω` with the derivatives of `f - f₀` of order `≤ 2` bounded by `ε`.
If `a, b : ℂ → X` are differentiable at `z ∈ U` and `‖a z‖ + ‖b z‖ < ρ`, then
`N w = f (w, a w + b w) - f (w, a w) - D_x f₀ (w, 0) (b w)` satisfies, with `s = ‖a z‖ + ‖b z‖`,
`‖N z‖ ≤ (M s + ε) ‖b z‖` and
`‖DN z‖ ≤ (M s + ε) (‖b z‖ + ‖Db z‖) + M ‖b z‖ ‖Da z‖`. -/
theorem norm_superposition_remainder_and_fderiv_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set ℂ) (hU : IsOpen U) (ρ M ε : ℝ) (f f₀ : ℂ × X → Y)
    (hf : ContDiffOn ℝ 3 f (U ×ˢ ball (0 : X) ρ)) (hf₀ : ContDiffOn ℝ 2 f₀ (U ×ˢ ball (0 : X) ρ))
    (hM : ∀ x ∈ U ×ˢ ball (0 : X) ρ, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ M)
    (hε : ∀ x ∈ U ×ˢ ball (0 : X) ρ, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun y => f y - f₀ y) x‖ ≤ ε)
    (a b : ℂ → X) (z : ℂ) (hz : z ∈ U) (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (hab : ‖a z‖ + ‖b z‖ < ρ) :
    ‖f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)‖ ≤
        (M * (‖a z‖ + ‖b z‖) + ε) * ‖b z‖ ∧
      ‖fderiv ℝ (fun w => f (w, a w + b w) - f (w, a w) - fderiv ℝ (fun x => f₀ (w, x)) 0 (b w))
          z‖ ≤
        (M * (‖a z‖ + ‖b z‖) + ε) * (‖b z‖ + ‖fderiv ℝ b z‖) + M * ‖b z‖ * ‖fderiv ℝ a z‖ := by
  sorry

end DbarRegularity
