import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: fibre coordinates of a map close to the zero section of a graph chart.
Let `Φ` be a graph chart of width `c` around `(Γ₀, u₀)`, `w = cylWeight Γ₀`, `β > 0` and `K ∈ ℝ`. There are `s₀ > 0` and `K'`, and for
every `κ > 0` a `κ₁ > 0`, such that for every `U`, smooth on the closed unit disk minus `Γ₀`, with `‖U - u₀‖` and `w ‖DU - Du₀‖` at
most `κ₁ w ^ β ‖u₀‖` and `w ^ k ‖D^k U‖ ≤ K ‖u₀‖` for `k ≤ 3` on the punctured open disk, there are `pr, b : ℂ → ℂ`, smooth on the
closed disk minus `Γ₀`, with `‖b‖ < c` and `Φ (pr z, b z) = U z`, where `(pr z, b z)` is the only preimage `(ζ, y)` of `U z` with
`‖ζ - z‖ ≤ s₀ w(z)` and `‖y‖ ≤ s₀`. On the punctured open disk `‖pr - id‖ ≤ κ w`, `‖D pr - id‖ ≤ κ`, `‖b‖ ≤ κ w ^ β`,
`w ‖Db‖ ≤ κ w ^ β`, `w ^ k ‖D^k pr‖ ≤ K' w` and `w ^ k ‖D^k b‖ ≤ K'` for `1 ≤ k ≤ 3`. -/
theorem exists_fibre_coordinates_of_close_graphChart (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (u₀ : ℂ → V 1)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ s₀ > 0, ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ U : ℂ → V 1,
      ContDiffOn ℝ ∞ U (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖U z - u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ U z - fderiv ℝ u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖) →
      (∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k U z‖ ≤ K * ‖u₀ z‖) →
      ∃ pr b : ℂ → ℂ, ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
        ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖b z‖ < c ∧ Φ (pr z, b z) = U z ∧
          ∀ ζ y : ℂ, ‖ζ - z‖ ≤ s₀ * cylWeight Γ₀ z → ‖y‖ ≤ s₀ → Φ (ζ, y) = U z →
            ζ = pr z ∧ y = b z) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ * cylWeight Γ₀ z ∧
          ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ ∧
          ‖b z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ κ * cylWeight Γ₀ z ^ β) ∧
        ∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ K' * cylWeight Γ₀ z ∧
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ K' := by
  sorry

end FiniteEnergyPlane
