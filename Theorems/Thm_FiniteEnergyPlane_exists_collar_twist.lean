import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Rotation of a collar of the unit circle in `ℂ × ℝ` by the angle `Θ(u)`, equal to the inclusion of `ℂ`
inside the disk of radius `1 - ε`, with bounds that do not depend on `ε`. -/
theorem exists_collar_twist (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 / 4 → ∃ κ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ κ ∧ Function.Injective κ ∧
      (∀ z, Function.Injective (fderiv ℝ κ z)) ∧ (∀ z, ‖z‖ ≤ 1 - ε → κ z = (z, 0)) ∧
      (∀ z, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖κ z - (z, 0)‖ ≤ C * ε ∧ ‖fderiv ℝ κ z‖ ≤ C ∧
        ‖fderiv ℝ κ z (Complex.I * z) - (Complex.I * z, 0)‖ ≤ C * ε) ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, |q| ≤ ε / 2 →
        κ ((1 - q) • u) = ((1 - q * Real.cos (Θ u)) • u, q * Real.sin (Θ u)) := by
  sorry

end FiniteEnergyPlane
