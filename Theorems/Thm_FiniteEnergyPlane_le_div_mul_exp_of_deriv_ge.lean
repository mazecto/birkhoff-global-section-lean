import Mathlib

namespace FiniteEnergyPlane

open Set Filter Topology

/-- If `a → 0` at `+∞` and `a' ≥ -K e^{-βs}` on `(s₀, ∞)` with `β > 0`, then
`a s ≤ (K/β) e^{-βs}` for all `s > s₀`. -/
theorem le_div_mul_exp_of_deriv_ge (a a' : ℝ → ℝ) (s₀ K β : ℝ) (hβ : 0 < β)
    (hd : ∀ s > s₀, HasDerivAt a (a' s) s) (ha : Tendsto a atTop (𝓝 0))
    (hineq : ∀ s > s₀, -(K * Real.exp (-(β * s))) ≤ a' s) :
    ∀ s > s₀, a s ≤ K / β * Real.exp (-(β * s)) := by
  sorry

end FiniteEnergyPlane
