import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Reparametrization of a map over a punctured disk by its base component. Let `Γ₀` be a finite subset of the open unit disk,
`w = cylWeight Γ₀`, `β > 0` and `K ∈ ℝ`. There is `K'`, and for every `κ > 0` a `κ₁ > 0`, such that the following holds for maps
`pr, b : ℂ → ℂ`, smooth on the closed unit disk minus `Γ₀`, with `‖pr - id‖ ≤ κ₁ w`, `‖D pr - id‖ ≤ κ₁`, `‖b‖ ≤ κ₁ w ^ β`,
`w ‖Db‖ ≤ κ₁ w ^ β`, `w ^ k ‖D^k pr‖ ≤ K w` and `w ^ k ‖D^k b‖ ≤ K` (`1 ≤ k ≤ 3`) on the punctured open disk, `pr` preserving the
unit circle and `b` real on it: `pr` is a bijection of the punctured open disk with bijective derivative, and `b = v ∘ pr` there
for some `v`, smooth off `Γ₀` and real on the unit circle, with `‖v‖ ≤ κ w ^ β`, `w ‖Dv‖ ≤ κ w ^ β`, `w ^ 3 ‖D³v‖ ≤ K'`. -/
theorem exists_section_of_close_param (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ pr b : ℂ → ℂ,
      ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ₁ * cylWeight Γ₀ z ∧
        ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ₁ ∧
        ‖b z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β ∧
        cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β) →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ K * cylWeight Γ₀ z ∧
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ K) →
      (∀ t : ℝ, ‖pr (ccwLoop 1 t)‖ = 1 ∧ (b (ccwLoop 1 t)).im = 0) →
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧ (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
        BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Function.Bijective (fderiv ℝ pr z) ∧
          v (pr z) = b z) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K' := by
  sorry

end FiniteEnergyPlane
