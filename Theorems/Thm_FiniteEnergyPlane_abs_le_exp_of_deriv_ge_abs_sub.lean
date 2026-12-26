import Mathlib

namespace FiniteEnergyPlane

open Set Filter Topology

/-- If `a → 0` at `+∞` and `a' ≥ |a| - K e^{-βs}` on `(s₀, ∞)` with `β > 0`, then `|a|` is
bounded by a decaying exponential for large `s`. -/
theorem abs_le_exp_of_deriv_ge_abs_sub (a a' : ℝ → ℝ) (s₀ K β : ℝ) (hβ : 0 < β)
    (hd : ∀ s > s₀, HasDerivAt a (a' s) s) (ha : Tendsto a atTop (𝓝 0))
    (hineq : ∀ s > s₀, |a s| - K * Real.exp (-(β * s)) ≤ a' s) :
    ∃ κ > 0, ∃ C s₁ : ℝ, ∀ s ≥ s₁, |a s| ≤ C * Real.exp (-(κ * s)) := by
  sorry

end FiniteEnergyPlane
