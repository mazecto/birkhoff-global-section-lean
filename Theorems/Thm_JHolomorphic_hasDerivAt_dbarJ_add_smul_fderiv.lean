import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- Variations of a `J`-holomorphic map along its own reparametrizations. Let `u` be `C²` and
`J`-holomorphic on an open set `U`, with `J` differentiable and `J² = -1` along `u(U)`, and let `v` be a
complex-valued function differentiable on `U`. Then the first variation at `τ = 0` of
`τ ↦ ∂̄_J(u + τ ξ)(z)`, `ξ(w) = Du(w) v(w)`, is `Du(z) (∂ₛv + i ∂ₜv)(z)`. -/
theorem hasDerivAt_dbarJ_add_smul_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E) (hu : ContDiffOn ℝ 2 u U)
    (hJ : ∀ z ∈ U, DifferentiableAt ℝ J (u z))
    (hJJ : ∀ z ∈ U, (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : IsJHolomorphicOn J U u) (v : ℂ → ℂ) (hv : ∀ z ∈ U, DifferentiableAt ℝ v z)
    (z : ℂ) (hz : z ∈ U) :
    HasDerivAt (fun τ : ℝ => dbarJ J (u + τ • fun w => fderiv ℝ u w (v w)) z)
      (fderiv ℝ u z (fderiv ℝ v z 1 + Complex.I * fderiv ℝ v z Complex.I)) 0 := by
  sorry

end JHolomorphic
