import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- **Interpolation in the cylindrical metric.** Let `w = cylWeight Γ₀`, `β > 0` and `K ∈ ℝ`. For
every `κ' > 0` there is `κ > 0` such that every `C³` map `v` on the open unit disk minus `Γ₀` with
`w ‖Dv‖ ≤ κ w ^ β` and `w ^ 3 ‖D³v‖ ≤ K` satisfies `w ^ 2 ‖D²v‖ ≤ κ' w ^ (β / 2)` there. -/
theorem exists_weighted_second_deriv_le_of_third_deriv_le (Γ₀ : Finset ℂ) (β K : ℝ) (hβ : 0 < β)
    (κ' : ℝ) (hκ' : 0 < κ') :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ → ℂ, ContDiffOn ℝ 3 v (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 v z‖ ≤ κ' * cylWeight Γ₀ z ^ (β / 2) := by
  sorry

end FiniteEnergyPlane
