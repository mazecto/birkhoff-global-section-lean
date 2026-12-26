import Definitions.Def_JHolomorphic_Setting

open Metric MeasureTheory
open scoped NNReal

namespace JHolomorphic

/-- Let `g : ℂ → ℂ` be Lipschitz on `ball z₀ ρ` with `|∂ₛg + i ∂ₜg| ≤ M |g|` almost everywhere there. Then near
`z₀`, `g = θ · f` with `θ` continuous and nowhere zero on a closed disc `closedBall z₀ ε` (`ε < ρ`) and `f`
holomorphic on `ball z₀ ε`. -/
theorem exists_factorization_of_lipschitzOnWith_norm_dbar_le (g : ℂ → ℂ) (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (K : ℝ≥0) (hg : LipschitzOnWith K g (ball z₀ ρ)) (M : ℝ)
    (hM : ∀ᵐ z ∂(volume.restrict (ball z₀ ρ)),
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    ∃ ε > (0 : ℝ), ε < ρ ∧ ∃ θ f : ℂ → ℂ, ContinuousOn θ (closedBall z₀ ε) ∧
      (∀ z ∈ closedBall z₀ ε, θ z ≠ 0) ∧ DifferentiableOn ℂ f (ball z₀ ε) ∧
      ∀ z ∈ ball z₀ ε, g z = θ z * f z := by
  sorry

end JHolomorphic
