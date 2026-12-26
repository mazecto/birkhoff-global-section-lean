import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- Let `E` have real dimension `2n`, let `U ⊆ ℂ` be open and let `J̄ : U → End_ℝ(E)` be smooth with
`J̄(z)² = -1`. Let `h : U → E` be smooth with `‖∂ₛh + J̄(z) ∂ₜh‖ ≤ M ‖h‖` on `U`, and let `z₀ ∈ U`.
Then for some `ε > 0` with `B(z₀, ε) ⊆ U` there are a continuous `Θ : B̄(z₀, ε) → Hom_ℝ(ℂⁿ, E)`
with every `Θ(z)` bijective and `Θ(z) ∘ i = J̄(z) ∘ Θ(z)`, and a holomorphic
`f : B(z₀, ε) → ℂⁿ` with `h = Θ f` on `B(z₀, ε)`. -/
theorem exists_factorization_of_norm_dbar_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) (hn : Module.finrank ℝ E = 2 * n)
    (Jbar : ℂ → E →L[ℝ] E) (U : Set ℂ) (hU : IsOpen U) (hJbar : ContDiffOn ℝ ∞ Jbar U)
    (hJbar2 : ∀ z ∈ U, (Jbar z).comp (Jbar z) = -ContinuousLinearMap.id ℝ E)
    (h : ℂ → E) (hh : ContDiffOn ℝ ∞ h U) (M : ℝ)
    (hM : ∀ z ∈ U, ‖fderiv ℝ h z 1 + Jbar z (fderiv ℝ h z Complex.I)‖ ≤ M * ‖h z‖)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ ε > (0 : ℝ), ball z₀ ε ⊆ U ∧ ∃ Θ : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] E,
      ∃ f : ℂ → EuclideanSpace ℂ (Fin n), ContinuousOn Θ (closedBall z₀ ε) ∧
        (∀ z ∈ closedBall z₀ ε, Function.Bijective (Θ z) ∧
          ∀ w, Θ z (Complex.I • w) = Jbar z (Θ z w)) ∧
        DifferentiableOn ℂ f (ball z₀ ε) ∧ ∀ z ∈ ball z₀ ε, h z = Θ z (f z) := by
  sorry

end JHolomorphic
