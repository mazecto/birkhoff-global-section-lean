import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A continuous real function on a disc has a level set with a non-isolated point. -/
theorem exists_tendsto_eq_of_continuousOn_ball (c : ℂ → ℝ) (z₁ : ℂ) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn c (ball z₁ r)) :
    ∃ z ∈ ball z₁ r, ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 z) ∧
      ∀ k, s k ∈ ball z₁ r ∧ s k ≠ z ∧ c (s k) = c z := by
  sorry

end FiniteEnergyPlane
