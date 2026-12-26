import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A smooth map `ψ` of the line with `ψ' > 0` and `ψ(s + 1) = ψ(s) + 1` has a smooth inverse with the same
periodicity. -/
theorem exists_contDiff_inverse_add_one (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ s, 0 < deriv ψ s)
    (hp : ∀ s, ψ (s + 1) = ψ s + 1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, ψ (χ t) = t) ∧ (∀ s, χ (ψ s) = s) ∧
      ∀ t, χ (t + 1) = χ t + 1 := by
  sorry

end FiniteEnergyPlane
