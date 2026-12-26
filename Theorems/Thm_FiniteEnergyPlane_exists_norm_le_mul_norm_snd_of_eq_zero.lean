import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A `C¹` map on an open subset of a product `E × F` that vanishes on `E × {0}` is bounded near a
point `(x₀, 0)` by a multiple of the norm of the second coordinate. -/
theorem exists_norm_le_mul_norm_snd_of_eq_zero {E F X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : E × F → X) (U : Set (E × F)) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (h0 : ∀ x : E, (x, (0 : F)) ∈ U → f (x, 0) = 0) (x₀ : E) (hx₀ : (x₀, (0 : F)) ∈ U) :
    ∃ r > 0, ∃ M : ℝ, ∀ q ∈ ball (x₀, (0 : F)) r, ‖f q‖ ≤ M * ‖q.2‖ := by
  sorry

end FiniteEnergyPlane
