import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Normalizing maps near a given one by automorphisms of the unit disk. Let `u : ℂ → E` be `C²` on the
closed unit disk `D̄` and let `ℓ₀, ℓ₁, ℓ₂` be linear functionals on maps `ℂ → E` that are bounded by the
supremum norm on `D̄`, such that the `3 × 3` matrix `ℓᵢ (Du · Xⱼ)` is invertible, where
`X₀ = 1 - z²`, `X₁ = i (1 + z²)`, `X₂ = i z` and `Du` is the derivative within `D̄`. Write
`φ_{a,α}(z) = e^{iα} (z - a) / (1 - ā z)`. Then for every `0 < η < 1` there are `δ > 0` and functions
`a`, `α` on maps such that for every `w` that is `C¹` on `D̄` and `δ`-close to `u` in `C¹(D̄)`:
`|a w| < η`, `|α w| < η`, `ℓᵢ (w ∘ φ_{a w, α w}) = ℓᵢ u` for `i = 0, 1, 2`, `w ∘ φ_{a w, α w}` is
`η`-close to `u` in `C¹(D̄)`, and `w ∘ φ_{a w, α w}` depends continuously on `w`: uniformly on `D̄`,
for the `C¹(D̄)` distance, among such maps. -/
theorem exists_mobius_normalization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℂ → E) (hu : ContDiffOn ℝ 2 u (closedBall 0 1)) (ℓ : Fin 3 → (ℂ → E) →ₗ[ℝ] ℝ) (C : ℝ)
    (hℓ : ∀ i (f : ℂ → E) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hdet : (Matrix.of fun i j : Fin 3 => ℓ i (fun z => fderivWithin ℝ u (closedBall 0 1) z
      (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2), fun z => Complex.I * z] j z))).det ≠ 0)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ (δ : ℝ) (a : (ℂ → E) → ℂ) (α : (ℂ → E) → ℝ), 0 < δ ∧
      (∀ w : ℂ → E, ContDiffOn ℝ 1 w (closedBall 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        ‖a w‖ < η ∧ |α w| < η ∧
        (∀ i, ℓ i (fun z => w (Complex.exp (α w * Complex.I) *
          ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))) = ℓ i u) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          ‖w (Complex.exp (α w * Complex.I) * ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z))) -
              u z‖ ≤ η ∧
            ‖fderivWithin ℝ (fun z => w (Complex.exp (α w * Complex.I) *
                ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))) (closedBall 0 1) z -
              fderivWithin ℝ u (closedBall 0 1) z‖ ≤ η) ∧
        ∀ ε > 0, ∃ σ > 0, ∀ w' : ℂ → E, ContDiffOn ℝ 1 w' (closedBall 0 1) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - w z‖ ≤ σ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ ≤ σ) →
          ∀ z ∈ closedBall (0 : ℂ) 1,
            ‖w' (Complex.exp (α w' * Complex.I) * ((z - a w') / (1 - (starRingEnd ℂ) (a w') * z))) -
              w (Complex.exp (α w * Complex.I) * ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))‖ ≤
              ε) := by
  sorry

end FiniteEnergyPlane
