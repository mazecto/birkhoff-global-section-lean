import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace JHolomorphic

open Metric
open scoped ContDiff

/-- The first variation of `∂̄_J` at `u₀` in a chart. Let `Φ : ℂ × E → E` be smooth on
`D̄ × B(0, r)` with `Φ (z, 0) = u₀ z` and `D_v Φ (z, 0) = id` for `z ∈ D̄`, and let
`f (z, (v, P)) = DΦ(z, v)(1, P 1) + J(Φ(z, v)) DΦ(z, v)(i, P i)` (so that
`∂̄_J (w ↦ Φ (w, ξ w)) z = f (z, (ξ z, Dξ z))`). At a point `z` of the open disk where `J` is
differentiable at `u₀ z` and `η` is differentiable, `d/dτ|₀ ∂̄_J(u₀ + τ η)(z)` equals the partial derivative
of `f (z, ·)` at `0` applied to `(η z, Dη z)`. -/
theorem deriv_dbarJ_eq_fderiv_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u₀ : ℂ → E) (r : ℝ) (hr : 0 < r) (Φ : ℂ × E → E)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ E)
    (f : ℂ × (E × (ℂ →L[ℝ] E)) → E)
    (hf : ∀ x, f x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I)))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hJ : DifferentiableAt ℝ J (u₀ z)) (η : ℂ → E)
    (hη : DifferentiableAt ℝ η z) :
    deriv (fun τ : ℝ => dbarJ J (u₀ + τ • η) z) 0 =
      fderiv ℝ (fun x => f (z, x)) 0 (η z, fderiv ℝ η z) := by
  sorry

end JHolomorphic
