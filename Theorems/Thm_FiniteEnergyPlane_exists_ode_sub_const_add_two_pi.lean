import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `g(s, a)` be smooth, `1`-periodic in `s` and `2π`-periodic in `a`. If some solution of
`α' = g(s, α)` gains more than `2π` over `[0, 1]`, then for some `b > 0` the equation `α' = g(s, α) - b`
has a smooth solution with `α(s + 1) = α(s) + 2π`. -/
theorem exists_ode_sub_const_add_two_pi (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (h1 : ∀ s a, g (s + 1, a) = g (s, a)) (h2 : ∀ s a, g (s, a + 2 * π) = g (s, a))
    (α₀ : ℝ → ℝ) (hα₀ : ∀ s, HasDerivAt α₀ (g (s, α₀ s)) s) (hgain : 2 * π < α₀ 1 - α₀ 0) :
    ∃ (b : ℝ) (α : ℝ → ℝ), 0 < b ∧ ContDiff ℝ ∞ α ∧ (∀ s, HasDerivAt α (g (s, α s) - b) s) ∧
      ∀ s, α (s + 1) = α s + 2 * π := by
  sorry

end FiniteEnergyPlane
