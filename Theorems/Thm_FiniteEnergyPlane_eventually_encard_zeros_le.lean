import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Small perturbations do not increase the number of nondegenerate zeros. Let `X`, `g` be smooth planar fields and `U` an open set with compact closure such that `X` has no
zeros on the frontier of `U` and only nondegenerate zeros in `U`. For small `a` the field `X + a • g` has at most as many zeros in `U` as `X`. -/
theorem eventually_encard_zeros_le (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (U : Set ℂ) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), {z | z ∈ U ∧ X z + a • g z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard := by
  sorry

end FiniteEnergyPlane
