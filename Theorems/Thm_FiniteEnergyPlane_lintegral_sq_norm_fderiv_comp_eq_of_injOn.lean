import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal

/-- Conformal invariance of the Dirichlet integral. Let `W ⊆ ℂ` be measurable, `f : ℂ → ℂ` complex
differentiable at every point of `W` and injective on `W`, and `v : ℂ → E` real differentiable at
`f z` for every `z ∈ W`, with `E` a real normed space. Then
`∫_W ‖D(v ∘ f)‖² = ∫_{f(W)} ‖Dv‖²`, where `‖·‖` is the operator norm of the real derivative. -/
theorem lintegral_sq_norm_fderiv_comp_eq_of_injOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ℂ → E) (f : ℂ → ℂ) (W : Set ℂ) (hW : MeasurableSet W)
    (hf : ∀ z ∈ W, DifferentiableAt ℂ f z) (hinj : Set.InjOn f W)
    (hv : ∀ z ∈ W, DifferentiableAt ℝ v (f z)) :
    ∫⁻ z in W, ENNReal.ofReal (‖fderiv ℝ (fun z => v (f z)) z‖ ^ 2) =
      ∫⁻ z in f '' W, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
