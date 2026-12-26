import Definitions.Def_JHolomorphic_Setting
import Mathlib
import Theorems.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul

section




namespace JHolomorphic

open Metric Filter Topology

private theorem deriv_dbarJ_add_smul_linear_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ η : ℂ → E) (z : ℂ) (a b : ℝ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) (hJ : DifferentiableAt ℝ J (u z)) :
    deriv (fun τ : ℝ => dbarJ J (u + τ • (a • ξ + b • η)) z) 0 =
      a • deriv (fun τ : ℝ => dbarJ J (u + τ • ξ) z) 0 +
        b • deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 := by
  have hξ' : DifferentiableAt ℝ (a • ξ) z := hξ.const_smul a
  have hη' : DifferentiableAt ℝ (b • η) z := hη.const_smul b
  have hc : DifferentiableAt ℝ (a • ξ + b • η) z := hξ'.add hη'
  rw [(hasDerivAt_dbarJ_add_smul J u _ z hu hc hJ).deriv,
    (hasDerivAt_dbarJ_add_smul J u ξ z hu hξ hJ).deriv,
    (hasDerivAt_dbarJ_add_smul J u η z hu hη hJ).deriv]
  rw [fderiv_add hξ' hη', fderiv_const_smul hξ a, fderiv_const_smul hη b]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, smul_add]
  abel

end JHolomorphic

open JHolomorphic

open Metric Filter Topology

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ η : ℂ → E) (z : ℂ) (a b : ℝ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) (hJ : DifferentiableAt ℝ J (u z)) :
    deriv (fun τ : ℝ => dbarJ J (u + τ • (a • ξ + b • η)) z) 0 =
      a • deriv (fun τ : ℝ => dbarJ J (u + τ • ξ) z) 0 +
        b • deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 :=
  deriv_dbarJ_add_smul_linear_aux J u ξ η z a b hu hξ hη hJ

end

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
  first
  | exact _root_.solution J u ξ η z a b hu hξ hη hJ
  | (apply _root_.solution <;> assumption)

end JHolomorphic
