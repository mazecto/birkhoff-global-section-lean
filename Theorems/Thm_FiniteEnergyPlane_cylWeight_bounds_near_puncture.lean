import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric

/-- Near a puncture `w₀ ∈ Γ₀` the weight `cylWeight Γ₀` is comparable to `‖z - w₀‖` and has bounded
derivative, and no other puncture is close. -/
theorem cylWeight_bounds_near_puncture (Γ₀ : Finset ℂ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ K > 0, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      z ∉ (Γ₀ : Set ℂ) ∧ K⁻¹ * ‖z - w₀‖ ≤ cylWeight Γ₀ z ∧ cylWeight Γ₀ z ≤ K * ‖z - w₀‖ ∧
        ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ K := by
  sorry

end FiniteEnergyPlane
