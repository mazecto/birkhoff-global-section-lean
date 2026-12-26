import Mathlib

namespace FiniteEnergyPlane

open Set

/-- If `F' = 2D` and `|D| ≤ Λ F` with `F ≥ 0` on `[s₀, ∞)`, then `F(σ) ≤ e^{2Λ} F(s)` for all
`s, σ ≥ s₀` with `|σ - s| ≤ 1`. -/
theorem le_exp_mul_of_abs_deriv_le (F D : ℝ → ℝ) (s₀ Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hd : ∀ x ≥ s₀, HasDerivAt F (2 * D x) x) (hD : ∀ x ≥ s₀, |D x| ≤ Λ * F x)
    (hF0' : ∀ x ≥ s₀, 0 ≤ F x)
    {s σ : ℝ} (hs : s₀ ≤ s) (hσ : s₀ ≤ σ) (h1 : |σ - s| ≤ 1) :
    F σ ≤ Real.exp (2 * Λ) * F s := by
  sorry

end FiniteEnergyPlane
