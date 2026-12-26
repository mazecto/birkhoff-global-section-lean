import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open Metric

/-- Lipschitz bound along a slice `{z} × B_X(0, ρ)` of `U × B_X(0, ρ) ⊆ ℂ × X`: if `G : ℂ × X → E` is
differentiable at every point of `U ×ˢ ball 0 ρ` with `‖DG‖ ≤ K` there, then for `z ∈ U` and
`x, x' ∈ ball 0 ρ` we have `‖G (z, x') - G (z, x)‖ ≤ K ‖x' - x‖`. -/
theorem norm_sub_le_of_norm_fderiv_le_on_slice {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ℂ) (ρ K : ℝ) (G : ℂ × X → E)
    (hG : ∀ y ∈ U ×ˢ ball (0 : X) ρ, DifferentiableAt ℝ G y)
    (hK : ∀ y ∈ U ×ˢ ball (0 : X) ρ, ‖fderiv ℝ G y‖ ≤ K)
    {z : ℂ} (hz : z ∈ U) {x x' : X} (hx : x ∈ ball (0 : X) ρ) (hx' : x' ∈ ball (0 : X) ρ) :
    ‖G (z, x') - G (z, x)‖ ≤ K * ‖x' - x‖ := by
  sorry

end DbarRegularity
