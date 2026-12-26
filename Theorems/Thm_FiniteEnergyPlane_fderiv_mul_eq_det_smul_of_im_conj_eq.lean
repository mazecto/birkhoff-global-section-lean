import Mathlib

namespace FiniteEnergyPlane

open Metric

/-- A vector field in a chart inverting `ψ`. Let `ψ, φ : ℂ → ℂ` be `C¹` with `ψ (φ ζ) = ζ` on
`ball 0 r`, `det Dψ > 0` at the points `φ ζ`, and let `Y : ℂ → ℂ` and `c : ℝ` satisfy
`Im(conj (Y (φ ζ)) · v) = c · Im(conj (ψ (φ ζ)) · Dψ(φ ζ) v)` for all `v` and `ζ ∈ ball 0 r`. Then on
`ball 0 r` the Jacobian of `φ` is positive and `Dφ(ζ)(c ζ) = det Dφ(ζ) · Y (φ ζ)`. -/
theorem fderiv_mul_eq_det_smul_of_im_conj_eq (Y ψ φ : ℂ → ℂ) (c r : ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hφ : ContDiff ℝ 1 φ) (hinv : ∀ ζ ∈ ball (0 : ℂ) r, ψ (φ ζ) = ζ)
    (hdet : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ ψ (φ ζ) : ℂ →ₗ[ℝ] ℂ))
    (h : ∀ ζ ∈ ball (0 : ℂ) r, ∀ v : ℂ, (starRingEnd ℂ (Y (φ ζ)) * v).im =
      c * (starRingEnd ℂ (ψ (φ ζ)) * fderiv ℝ ψ (φ ζ) v).im) :
    ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) ∧
      fderiv ℝ φ ζ ((c : ℂ) * ζ) = LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) • Y (φ ζ) := by
  sorry

end FiniteEnergyPlane
