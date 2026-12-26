import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- Let `g : ℂ → ℂⁿ` be `C¹` on the disc `D_ρ` with `‖∂ₛg + i ∂ₜg‖ ≤ M ‖g‖` on `D_ρ`. Then for some
`ε > 0` there are a continuous `Φ : D̄_ε → End_ℂ(ℂⁿ)` with every `Φ(z)` bijective and a holomorphic
`f : D_ε → ℂⁿ` with `g = Φ f` on `D_ε`. -/
theorem exists_similarity_of_norm_dbar_le (n : ℕ) (ρ M : ℝ) (hρ : 0 < ρ) (g : ℂ → EuclideanSpace ℂ (Fin n))
    (hg : ContDiffOn ℝ 1 g (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : ℂ) ρ,
      ‖fderiv ℝ g z 1 + Complex.I • fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    ∃ ε > (0 : ℝ), ∃ Φ : ℂ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      ∃ f : ℂ → EuclideanSpace ℂ (Fin n), ContinuousOn Φ (closedBall 0 ε) ∧
        (∀ z ∈ closedBall (0 : ℂ) ε, Function.Bijective (Φ z)) ∧
        DifferentiableOn ℂ f (ball 0 ε) ∧ ∀ z ∈ ball (0 : ℂ) ε, g z = Φ z (f z) := by
  sorry

end JHolomorphic
