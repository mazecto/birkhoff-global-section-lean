import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `μ < 0`, `‖V₀‖ ≥ m` and `‖r₁‖, ‖r₂‖ ≤ m / 2`. If
`e^{μs} (V₀ + r₁) = e^{μs'} (V₀ + r₂)`, then `-μ |s - s'| m / 2 ≤ ‖r₁ - r₂‖`. -/
theorem mul_abs_sub_le_norm_sub_of_exp_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ m : ℝ} (hμ : μ < 0)
    {V₀ r₁ r₂ : E} (hm : m ≤ ‖V₀‖) (hr₁ : ‖r₁‖ ≤ m / 2) (hr₂ : ‖r₂‖ ≤ m / 2) :
    ∀ s s' : ℝ, Real.exp (μ * s) • (V₀ + r₁) = Real.exp (μ * s') • (V₀ + r₂) →
      (-μ) * |s - s'| * (m / 2) ≤ ‖r₁ - r₂‖ := by
  sorry

end FiniteEnergyPlane
