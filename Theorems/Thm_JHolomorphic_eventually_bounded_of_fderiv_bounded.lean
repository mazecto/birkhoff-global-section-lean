import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Filter Topology Set Metric
open scoped ContDiff

/-- Locally bounded derivatives and a bound at one point give bounds on compact sets. Let `U` be open and connected, and let
`b k` be maps that, on every compact subset of `U` and for large `k`, are differentiable with derivatives bounded independently
of `k`. If `b k z₀` is bounded for large `k` at some `z₀ ∈ U`, then on every compact subset of `U` the maps `b k` are bounded
independently of `k`, for large `k`. -/
theorem eventually_bounded_of_fderiv_bounded {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (hU : IsOpen U) (hUc : IsPreconnected U)
    (b : ℕ → X → F) (z₀ : X) (hz₀ : z₀ ∈ U) (hb0 : ∃ A : ℝ, ∀ᶠ k in atTop, ‖b k z₀‖ ≤ A)
    (hgrad : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, DifferentiableAt ℝ (b k) z ∧ ‖fderiv ℝ (b k) z‖ ≤ M)
    (K : Set X) (hK : K ⊆ U) (hKc : IsCompact K) :
    ∃ A : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ‖b k z‖ ≤ A := by
  sorry

end JHolomorphic
