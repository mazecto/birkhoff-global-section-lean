import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `B : ℂ → E` satisfy `c ‖z - z'‖ ≤ (1 + ‖z‖ + ‖z'‖) ‖B z - B z'‖` for all `z, z'`. Then there
is `ε > 0` such that every differentiable `A` with `‖A z - B z‖ ≤ ε` and
`(1 + ‖z‖) ‖DA(z) - DB(z)‖ ≤ ε` for all `z` is injective with injective derivative everywhere. -/
theorem exists_injective_of_weighted_lower_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (hc : 0 < c) :
    ∃ ε > 0, ∀ A B : ℂ → E, Differentiable ℝ A → Differentiable ℝ B →
      (∀ z z', c * ‖z - z'‖ ≤ (1 + ‖z‖ + ‖z'‖) * ‖B z - B z'‖) →
      (∀ z, ‖A z - B z‖ ≤ ε) →
      (∀ z, (1 + ‖z‖) * ‖fderiv ℝ A z - fderiv ℝ B z‖ ≤ ε) →
      Function.Injective A ∧ ∀ z, Function.Injective (fderiv ℝ A z) := by
  sorry

end FiniteEnergyPlane
