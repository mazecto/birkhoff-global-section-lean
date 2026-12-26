import Mathlib

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `z₀` be a zero of a planar vector field `X` whose linearization there has positive trace and determinant. An integral
curve of `X` on `[a, ∞)` that avoids `z₀` does not tend to `z₀` at `+∞`. -/
theorem not_tendsto_atTop_of_source (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (σ : ℝ → ℂ) (a : ℝ)
    (hσ : ∀ t ≥ a, HasDerivAt σ (X (σ t)) t) (hne : ∀ t ≥ a, σ t ≠ z₀) :
    ¬ Tendsto σ atTop (𝓝 z₀) := by
  sorry

end FiniteEnergyPlane
