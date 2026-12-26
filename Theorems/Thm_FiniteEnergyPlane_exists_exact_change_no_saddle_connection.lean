import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.LinearAlgebra.Determinant

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Planar fields without saddle connections. Let `X` be a smooth vector field on `ℂ` and `U` a bounded open set without zeros of `X` on
its frontier, such that at every zero of `X` in `U` the linearization is invertible and the divergence is nonzero. There is a smooth
function `g` with compact support in `U` such that for arbitrarily small real `a` the field `Y = X + a (∂ₜg, -∂ₛg)` has only nondegenerate
zeros in `U`, and no nonconstant integral curve of `Y` in `U`, defined for all times, tends to zeros of `Y` in `U` with negative determinant
at both ends (the two zeros may be equal). -/
theorem exists_exact_change_no_saddle_connection (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (U : Set ℂ)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0)
    (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hdiv : ∀ z ∈ U, X z = 0 → (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im ≠ 0) :
    ∃ (g : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ g ∧ IsCompact K ∧ K ⊆ U ∧ tsupport g ⊆ K ∧
      ∀ δ > 0, ∃ a : ℝ, |a| < δ ∧ ∀ Y : ℂ → ℂ, (∀ z, Y z = X z + a • (⟨dt g z, -ds g z⟩ : ℂ)) →
        (∀ z ∈ U, Y z = 0 → LinearMap.det (fderiv ℝ Y z : ℂ →ₗ[ℝ] ℂ) ≠ 0) ∧
        ∀ σ : ℝ → ℂ, (∀ τ, HasDerivAt σ (Y (σ τ)) τ) → range σ ⊆ U → Y (σ 0) ≠ 0 →
          ∀ z₁ ∈ U, ∀ z₂ ∈ U, Y z₁ = 0 → LinearMap.det (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ) < 0 →
            Y z₂ = 0 → LinearMap.det (fderiv ℝ Y z₂ : ℂ →ₗ[ℝ] ℂ) < 0 →
            ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) := by
  sorry

end FiniteEnergyPlane
