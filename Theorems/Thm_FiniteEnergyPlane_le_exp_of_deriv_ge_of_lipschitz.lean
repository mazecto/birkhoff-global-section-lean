import Mathlib

namespace FiniteEnergyPlane

open Set Filter Topology

/-- If `|a| ≤ A e^{-κs}`, `E` is `M`-Lipschitz and `a' ≥ E - K e^{-βs}` on `(s₀, ∞)` with
`κ, β > 0`, then `E` is bounded above by a decaying exponential for large `s`. -/
theorem le_exp_of_deriv_ge_of_lipschitz (a a' E : ℝ → ℝ) (s₀ A κ M K β : ℝ) (hκ : 0 < κ)
    (hβ : 0 < β) (hd : ∀ s > s₀, HasDerivAt a (a' s) s)
    (ha : ∀ s > s₀, |a s| ≤ A * Real.exp (-(κ * s)))
    (hE : ∀ x > s₀, ∀ y > s₀, |E x - E y| ≤ M * |x - y|)
    (hineq : ∀ s > s₀, E s - K * Real.exp (-(β * s)) ≤ a' s) :
    ∃ κ' > 0, ∃ C s₁ : ℝ, ∀ s ≥ s₁, E s ≤ C * Real.exp (-(κ' * s)) := by
  sorry

end FiniteEnergyPlane
