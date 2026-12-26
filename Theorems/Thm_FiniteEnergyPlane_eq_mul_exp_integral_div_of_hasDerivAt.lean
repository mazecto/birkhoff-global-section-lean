import Mathlib

namespace FiniteEnergyPlane

/-- A nowhere-vanishing path `X : ℝ → ℂ` with continuous derivative `X'` satisfies
`X t = X 0 · exp (∫₀ᵗ X'/X)` for every `t`. -/
theorem eq_mul_exp_integral_div_of_hasDerivAt {X X' : ℝ → ℂ}
    (hX : ∀ t, HasDerivAt X (X' t) t) (hX' : Continuous X') (h0 : ∀ t, X t ≠ 0) (t : ℝ) :
    X t = X 0 * Complex.exp (∫ s in (0 : ℝ)..t, X' s / X s) := by
  sorry

end FiniteEnergyPlane
