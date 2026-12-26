import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology

/-- Linearity of the first variation of the nonlinear Cauchy–Riemann operator
`u ↦ ∂ₛu + J(u) ∂ₜu`: at a point `z` where `u`, `ξ`, `η` are differentiable and `J` is differentiable at
`u z`, the derivative at `τ = 0` of `τ ↦ ∂̄_J(u + τ (a ξ + b η))(z)` is `a` times that for `ξ` plus `b`
times that for `η`. -/
theorem deriv_dbarJ_add_smul_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ η : ℂ → E) (z : ℂ) (a b : ℝ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) (hJ : DifferentiableAt ℝ J (u z)) :
    deriv (fun τ : ℝ => dbarJ J (u + τ • (a • ξ + b • η)) z) 0 =
      a • deriv (fun τ : ℝ => dbarJ J (u + τ • ξ) z) 0 +
        b • deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 := by
  sorry

end JHolomorphic
