import Mathlib

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- `C¹`-small perturbations do not increase the number of nondegenerate zeros. Let `X` be a `C¹` planar field and `U` an open set with compact closure such that `X` has no zeros
on the frontier of `U` and only nondegenerate zeros in `U`. Every field that is `C¹`-close to `X` on the closure of `U` has at most as many zeros in `U` as `X`. -/
theorem exists_pos_encard_zeros_le_of_norm_sub_le (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (U : Set ℂ) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∃ ε > 0, ∀ Y : ℂ → ℂ, ContDiff ℝ 1 Y → (∀ z ∈ closure U, ‖Y z - X z‖ ≤ ε) →
      (∀ z ∈ closure U, ‖fderiv ℝ Y z - fderiv ℝ X z‖ ≤ ε) →
      {z | z ∈ U ∧ Y z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard := by
  sorry

end FiniteEnergyPlane
