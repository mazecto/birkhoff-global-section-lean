import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Cancelling a source and a saddle joined by a leaf. Let `X` be a smooth vector field on `ℂ` with `X z₁ = X z₂ = 0`, where `DX(z₁)` is a
positive multiple of the identity, `det DX(z₂) < 0` and `tr DX(z₂) > 0`, and let `σ` be an integral curve of `X` from `z₁` at `-∞` to `z₂` at
`+∞`. Put `K = {z₁, z₂} ∪ σ(ℝ)`. There is a smooth `W > 0` such that `W • X` has positive divergence on `K` and, for every open `N ⊇ K` and
`δ > 0`, there is a smooth `h` with compact support in `N` and `|h| < δ` for which the zeros of `W • X + (∂ₜh, -∂ₛh)` are exactly the zeros
of `X` other than `z₁` and `z₂`. -/
theorem exists_exact_change_cancel_zeros (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₁ z₂ : ℂ)
    (h₁ : X z₁ = 0) (c : ℝ) (hc : 0 < c) (hA : fderiv ℝ X z₁ = c • ContinuousLinearMap.id ℝ ℂ)
    (h₂ : X z₂ = 0) (hdet : LinearMap.det (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) < 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ))
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσb : Tendsto σ atBot (𝓝 z₁))
    (hσt : Tendsto σ atTop (𝓝 z₂)) :
    ∃ W : ℂ → ℝ, ContDiff ℝ ∞ W ∧ (∀ p, 0 < W p) ∧
      (∀ k ∈ insert z₁ (insert z₂ (range σ)), 0 < (fderiv ℝ (fun p => W p • X p) k 1).re +
        (fderiv ℝ (fun p => W p • X p) k Complex.I).im) ∧
      ∀ N : Set ℂ, IsOpen N → insert z₁ (insert z₂ (range σ)) ⊆ N → ∀ δ > 0,
        ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧ (∀ p, |h p| < δ) ∧
          ∀ p, W p • X p + (⟨dt h p, -ds h p⟩ : ℂ) = 0 ↔ X p = 0 ∧ p ≠ z₁ ∧ p ≠ z₂ := by
  sorry

end FiniteEnergyPlane
