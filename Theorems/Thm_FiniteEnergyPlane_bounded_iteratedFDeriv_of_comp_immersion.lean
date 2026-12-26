import Mathlib

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- Derivative bounds through a uniform immersion. Let `Ξ` be smooth on an open set `Ω` and let
`X` be smooth on the end `(s₀, ∞) × ℝ` with values in `Ω`. Suppose that along `X` every
derivative `D^m Ξ` with `m ≥ 1` is bounded far out on the end and `c ‖h‖ ≤ ‖DΞ(X(s, t)) h‖`. If
every derivative of order `≥ 1` of `Ξ ∘ X` is bounded far out on the end, then so is every
derivative of order `≥ 1` of `X`. -/
theorem bounded_iteratedFDeriv_of_comp_immersion {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ξ : E → F) (Ω : Set E) (hΩ : IsOpen Ω) (hΞ : ContDiffOn ℝ ∞ Ξ Ω)
    (X : ℝ × ℝ → E) (s₀ : ℝ) (hX : ContDiffOn ℝ ∞ X (Ioi s₀ ×ˢ univ))
    (hXΩ : ∀ s > s₀, ∀ t : ℝ, X (s, t) ∈ Ω)
    (hΞb : ∀ m : ℕ, 1 ≤ m → ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m Ξ (X (s, t))‖ ≤ C)
    (c : ℝ) (hc : 0 < c)
    (hlow : ∀ s > s₀, ∀ t : ℝ, ∀ h : E, c * ‖h‖ ≤ ‖fderiv ℝ Ξ (X (s, t)) h‖)
    (hY : ∀ m : ℕ, 1 ≤ m → ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p => Ξ (X p)) (s, t)‖ ≤ C) :
    ∀ m : ℕ, 1 ≤ m → ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖iteratedFDeriv ℝ m X (s, t)‖ ≤ C := by
  sorry

end FiniteEnergyPlane
