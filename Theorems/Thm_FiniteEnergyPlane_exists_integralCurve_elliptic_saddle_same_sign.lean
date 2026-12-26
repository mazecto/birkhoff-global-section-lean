import Mathlib

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Elliptic and hyperbolic zeros of the same sign. Let `X` be a smooth planar field pointing outwards along the unit circle, with finitely many zeros in the disk, all of
nonzero determinant and trace. Suppose no orbit in the disk joins two saddles, no nonconstant orbit in it is periodic, and `∑ sign(tr) sign(det) = 1`. If there is more than
one zero, some orbit in the disk joins a zero with positive determinant and a saddle whose traces have the same sign. -/
theorem exists_integralCurve_elliptic_saddle_same_sign (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (X z).re + z.im * (X z).im)
    (Z : Finset ℂ) (hZb : (Z : Set ℂ) ⊆ ball 0 1) (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, X z = 0 ↔ z ∈ Z)
    (hdet : ∀ z ∈ Z, LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (htr : ∀ z ∈ Z, LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hno : ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) → range σ ⊆ ball 0 1 → X (σ 0) ≠ 0 →
      ∀ a ∈ Z, ∀ b ∈ Z, LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 →
        ¬ (Tendsto σ atBot (𝓝 a) ∧ Tendsto σ atTop (𝓝 b)))
    (hper : ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) → range σ ⊆ ball 0 1 → X (σ 0) ≠ 0 →
      ∀ T > 0, ¬ ∀ t, σ (t + T) = σ t)
    (hsum : ∑ z ∈ Z, ((SignType.sign (LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) *
      ((SignType.sign (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1) (hcard : 1 < Z.card) :
    ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, 0 < LinearMap.det (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] ℂ) ∧ LinearMap.det (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) < 0 ∧
      0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] ℂ) * LinearMap.trace ℝ ℂ (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) ∧
      ∃ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) ∧ range σ ⊆ ball 0 1 ∧
        ((Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨ (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) := by
  sorry

end FiniteEnergyPlane
