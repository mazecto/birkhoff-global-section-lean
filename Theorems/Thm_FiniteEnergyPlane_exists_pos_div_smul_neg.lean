import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- A weight with negative divergence. Let `Φ` be the flow of a smooth compactly supported planar field `X` and `A` a compact forward invariant set such that every
point of `A` has a time `t > 0` at which `Φ t` contracts area. There is a smooth `W > 0` such that the divergence of `W • X` is negative on `A`. -/
theorem exists_pos_div_smul_neg (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (A : Set ℂ) (hA : IsCompact A) (hAi : ∀ t ≥ 0, ∀ x ∈ A, Φ t x ∈ A)
    (h : ∀ x ∈ A, ∃ t > 0, LinearMap.det (fderiv ℝ (Φ t) x : ℂ →ₗ[ℝ] ℂ) < 1) :
    ∃ W : ℂ → ℝ, ContDiff ℝ ∞ W ∧ (∀ z, 0 < W z) ∧ ∀ z ∈ A,
      (fderiv ℝ (fun w => W w • X w) z 1).re + (fderiv ℝ (fun w => W w • X w) z Complex.I).im < 0 := by
  sorry

end FiniteEnergyPlane
