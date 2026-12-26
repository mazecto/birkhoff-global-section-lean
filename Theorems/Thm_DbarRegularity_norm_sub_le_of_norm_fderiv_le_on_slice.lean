import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib

section




namespace DbarRegularity

open Metric Set Filter Topology ContinuousLinearMap

private theorem norm_sub_le_of_norm_fderiv_le_on_slice_aux {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ℂ) (ρ K : ℝ) (G : ℂ × X → E)
    (hG : ∀ y ∈ U ×ˢ ball (0 : X) ρ, DifferentiableAt ℝ G y)
    (hK : ∀ y ∈ U ×ˢ ball (0 : X) ρ, ‖fderiv ℝ G y‖ ≤ K)
    {z : ℂ} (hz : z ∈ U) {x x' : X} (hx : x ∈ ball (0 : X) ρ) (hx' : x' ∈ ball (0 : X) ρ) :
    ‖G (z, x') - G (z, x)‖ ≤ K * ‖x' - x‖ := by
  have hd : ∀ y ∈ ball (0 : X) ρ, HasFDerivWithinAt (fun y => G (z, y))
      ((fderiv ℝ G (z, y)).comp (inr ℝ ℂ X)) (ball (0 : X) ρ) y := fun y hy =>
    ((hG (z, y) ⟨hz, hy⟩).hasFDerivAt.comp y (hasFDerivAt_prodMk_right z y)).hasFDerivWithinAt
  refine (convex_ball (0 : X) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun y hy => ?_) hx hx'
  calc ‖(fderiv ℝ G (z, y)).comp (inr ℝ ℂ X)‖ ≤ ‖fderiv ℝ G (z, y)‖ * ‖inr ℝ ℂ X‖ :=
        opNorm_comp_le _ _
    _ ≤ K * 1 := mul_le_mul (hK (z, y) ⟨hz, hy⟩) (norm_inr_le_one ℝ ℂ X) (norm_nonneg _)
        ((norm_nonneg _).trans (hK (z, y) ⟨hz, hy⟩))
    _ = K := mul_one K

end DbarRegularity

open DbarRegularity

open Metric

private theorem solution {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ℂ) (ρ K : ℝ) (G : ℂ × X → E)
    (hG : ∀ y ∈ U ×ˢ ball (0 : X) ρ, DifferentiableAt ℝ G y)
    (hK : ∀ y ∈ U ×ˢ ball (0 : X) ρ, ‖fderiv ℝ G y‖ ≤ K)
    {z : ℂ} (hz : z ∈ U) {x x' : X} (hx : x ∈ ball (0 : X) ρ) (hx' : x' ∈ ball (0 : X) ρ) :
    ‖G (z, x') - G (z, x)‖ ≤ K * ‖x' - x‖ :=
  norm_sub_le_of_norm_fderiv_le_on_slice_aux U ρ K G hG hK hz hx hx'

end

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
  first
  | exact _root_.solution U ρ K G hG hK hz hx hx'
  | (apply _root_.solution <;> assumption)

end DbarRegularity
