import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Maps close to the zero section of a graph chart are graphs. Let `Φ` be a graph chart of width `c` around
`(Γ₀, u₀)` whose fibres over real `b` on the unit circle lift continuously to the parameter disk, `w = cylWeight Γ₀`,
`β > 0` and `K ∈ ℝ`. There is `K'`, and for every `κ > 0` a `κ₁ > 0`, such that every `U`, smooth on the closed unit disk minus
`Γ₀`, with `‖U - u₀‖` and `w ‖DU - Du₀‖` at most `κ₁ w ^ β ‖u₀‖`, with `w ^ k ‖D^k U‖ ≤ K ‖u₀‖` for `k ≤ 3`, and with boundary
loop in `e(B_ρ)` that is `κ₁`-close to that of `u₀` in the parameter disk, has the form `U z = Φ (pr z, v (pr z))` with `pr` a
bijection of the punctured open disk with bijective derivative and `v` smooth off `Γ₀`, real on the unit circle, with
`‖v‖ < c`, `‖v‖ ≤ κ w ^ β`, `w ‖Dv‖ ≤ κ w ^ β` and `w ^ 3 ‖D³v‖ ≤ K'`. -/
theorem exists_graph_param_of_close_graphChart (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (u₀ : ℂ → V 1)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)))
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ U : ℂ → V 1,
      ContDiffOn ℝ ∞ U (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖U z - u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ U z - fderiv ℝ u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖) →
      (∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k U z‖ ≤ K * ‖u₀ z‖) →
      (∃ c₁ c₀ : ℝ → ℂ, (∀ t, c₁ t ∈ ball (0 : ℂ) ρ ∧ U (ccwLoop 1 t) = e (c₁ t)) ∧
        (∀ t, c₀ t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c₀ t)) ∧
        ∀ t, dist (c₁ t) (c₀ t) < κ₁) →
      ∃ (v : ℂ → ℂ) (pr : ℂ → ℂ), ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧
        (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
        BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), DifferentiableAt ℝ pr z ∧
          Function.Bijective (fderiv ℝ pr z) ∧ Φ (pr z, v (pr z)) = U z) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ < c ∧
          ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K' := by
  sorry

end FiniteEnergyPlane
