import Mathlib

namespace FiniteEnergyPlane

open Filter Topology

/-- Linearization from an area identity. Let `Y, ψ : ℂ → ℂ` with `Y` differentiable at `z₀`, `ψ`
of class `C¹` and `ψ z₀ = 0`, and `c : ℝ`. If near `z₀` the field `Y` satisfies
`Im(conj (Y z) · v) = c · Im(conj (ψ z) · Dψ(z) v)` for all `v`, then the derivative of `Y` at `z₀`
is the multiple `c · det Dψ(z₀)` of the identity. -/
theorem fderiv_eq_smul_id_of_im_conj_eq (Y ψ : ℂ → ℂ) (z₀ : ℂ) (c : ℝ)
    (hY : DifferentiableAt ℝ Y z₀) (hψ : ContDiff ℝ 1 ψ) (hψ0 : ψ z₀ = 0)
    (h : ∀ᶠ z in 𝓝 z₀, ∀ v : ℂ, (starRingEnd ℂ (Y z) * v).im =
      c * (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im) :
    fderiv ℝ Y z₀ = (c * LinearMap.det (fderiv ℝ ψ z₀ : ℂ →ₗ[ℝ] ℂ)) • ContinuousLinearMap.id ℝ ℂ := by
  sorry

end FiniteEnergyPlane
