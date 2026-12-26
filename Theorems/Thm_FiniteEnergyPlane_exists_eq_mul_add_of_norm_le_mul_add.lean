import Mathlib

namespace FiniteEnergyPlane

open Metric

/-- An entire function of at most linear growth is affine: if `f : ℂ → ℂ` is complex
differentiable and `‖f z‖ ≤ C ‖z‖ + K` for all `z`, then `f z = A z + B` for some `A, B ∈ ℂ`. -/
theorem exists_eq_mul_add_of_norm_le_mul_add (f : ℂ → ℂ) (hf : Differentiable ℂ f) (C K : ℝ)
    (hb : ∀ z, ‖f z‖ ≤ C * ‖z‖ + K) : ∃ A B : ℂ, ∀ z, f z = A * z + B := by
  sorry

end FiniteEnergyPlane
