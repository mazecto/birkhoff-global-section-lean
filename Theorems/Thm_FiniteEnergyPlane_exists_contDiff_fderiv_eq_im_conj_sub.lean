import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A global primitive on the plane. Let `ψ, X : ℂ → ℂ` be smooth with
`det Dψ(z) = tr DX(z)` at every point. Then there is a smooth `g : ℂ → ℝ` with
`Dg(z) v = Im(conj (ψ z) · Dψ(z) v) / 2 - Im(conj (X z) · v)` for all `z` and `v`, i.e. `g` is a
primitive of the 1-form `ψ*((s dt - t ds)/2) - ι_X (ds ∧ dt)`. -/
theorem exists_contDiff_fderiv_eq_im_conj_sub (ψ X : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hX : ContDiff ℝ ∞ X)
    (h : ∀ z, LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z v, fderiv ℝ g z v =
      (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im / 2 - (starRingEnd ℂ (X z) * v).im := by
  sorry

end FiniteEnergyPlane
