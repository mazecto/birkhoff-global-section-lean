import Mathlib

namespace FiniteEnergyPlane

/-- Matching two finite sets of equal size. Let `A, A₀` be finite subsets of a metric space with
the same cardinality, distinct points of `A₀` at distance at least `2δ`, every point of `A` within
`δ` of a point of `A₀`, and every point of `A₀` within `δ` of a point of `A`. Then some bijection
`σ : A ≃ A₀` moves every point by less than `δ`, and `σ x` is the only point of `A₀` within `δ`
of `x`. -/
theorem exists_equiv_dist_lt_of_card_eq {X : Type*} [MetricSpace X] (A A₀ : Finset X) (δ : ℝ)
    (hcard : A.card = A₀.card) (hsep : ∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y → 2 * δ ≤ dist x y)
    (h₁ : ∀ x ∈ A, ∃ y ∈ A₀, dist x y < δ) (h₂ : ∀ y ∈ A₀, ∃ x ∈ A, dist x y < δ) :
    ∃ σ : A ≃ A₀, ∀ x : A, dist (x : X) (σ x : X) < δ ∧
      ∀ y ∈ A₀, dist (x : X) y < δ → y = σ x := by
  sorry

end FiniteEnergyPlane
