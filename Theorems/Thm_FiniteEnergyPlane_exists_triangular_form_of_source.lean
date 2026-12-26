import Mathlib

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `z₀` be a zero of a planar vector field `X` with linearization of positive trace and determinant, and let `W` be a neighbourhood
of `z₀`. There is a linear map `M`, upper triangular with positive diagonal, such that the ellipse `{|M(z - z₀)| ≤ 1}` lies in `W` and
`⟨M(z - z₀), M X(z)⟩ > 0` at its points other than `z₀`. -/
theorem exists_triangular_form_of_source (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀) :
    ∃ (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧ (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧
      ∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ W ∧
        (z ≠ z₀ → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) := by
  sorry

end FiniteEnergyPlane
