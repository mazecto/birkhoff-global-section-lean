import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- The first variation of the nonlinear Cauchy–Riemann operator `u ↦ ∂ₛu + J(u) ∂ₜu`: at a point `z`
where `u` and `ξ` are differentiable and `J` is differentiable at `u z`, the derivative at `τ = 0` of
`τ ↦ ∂̄_J(u + τ ξ)(z)` is `∂ₛξ + J(u) ∂ₜξ + (DJ(u) ξ) ∂ₜu`. -/
theorem hasDerivAt_dbarJ_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ : ℂ → E) (z : ℂ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hJ : DifferentiableAt ℝ J (u z)) :
    HasDerivAt (fun τ : ℝ => dbarJ J (u + τ • ξ) z)
      (fderiv ℝ ξ z 1 + J (u z) (fderiv ℝ ξ z Complex.I) +
        fderiv ℝ J (u z) (ξ z) (fderiv ℝ u z Complex.I)) 0 := by
  sorry

end JHolomorphic
