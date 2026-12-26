import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Every smooth function on the plane is the Jacobian determinant of a smooth map. For a smooth
`f : ℂ → ℝ` and a point `z₀` there is a smooth `ψ : ℂ → ℂ` with `ψ z₀ = 0` whose Jacobian
determinant equals `f` at every point. -/
theorem exists_contDiff_det_fderiv_eq (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (z₀ : ℂ) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ ψ z₀ = 0 ∧
      ∀ z, LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) = f z := by
  sorry

end FiniteEnergyPlane
