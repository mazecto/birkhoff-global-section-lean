import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.LinearAlgebra.Determinant

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Making the zeros of a planar field nondegenerate by a divergence-free change. Let `X` be a smooth vector field on `ℂ` and `U` a bounded
open set without zeros of `X` on its frontier. There are a smooth family of functions `h c : ℂ → ℝ`, `c ∈ ℂ`, with `h 0 = 0`, all supported in
one compact subset `K` of `U`, such that for arbitrarily small `c` every zero in `U` of `X + (∂ₜ(h c), -∂ₛ(h c))` is nondegenerate. -/
theorem exists_small_exact_change_zeros_nondegenerate (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X)
    (U : Set ℂ) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0) :
    ∃ (h : ℂ → ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ (fun q : ℂ × ℂ => h q.1 q.2) ∧ (∀ z, h 0 z = 0) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ c, tsupport (h c) ⊆ K) ∧
      ∀ δ > 0, ∃ c, ‖c‖ < δ ∧ ∀ z ∈ U, X z + (⟨dt (h c) z, -ds (h c) z⟩ : ℂ) = 0 →
        LinearMap.det (fderiv ℝ (fun z => X z + (⟨dt (h c) z, -ds (h c) z⟩ : ℂ)) z : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
  sorry

end FiniteEnergyPlane
