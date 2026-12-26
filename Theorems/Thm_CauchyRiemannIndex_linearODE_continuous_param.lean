import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Module.Basic

namespace CauchyRiemannIndex

open Filter Topology

/-- Continuous dependence on a parameter for linear equations: if `B(τ, t)` is a jointly
continuous family of bounded operators on a real normed space, `x₀(τ)` depends continuously on
`τ`, and `x τ` solves `x' = B(τ, t) x` with `x τ 0 = x₀ τ`, then `(τ, t) ↦ x τ t` is jointly
continuous on `X × [0, 1]`. -/
theorem linearODE_continuous_param {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : X × ℝ → E →L[ℝ] E) (hB : Continuous B) (x₀ : X → E)
    (hx₀ : Continuous x₀) (x : X → ℝ → E) (hx0 : ∀ τ, x τ 0 = x₀ τ)
    (hx : ∀ τ t, HasDerivAt (x τ) (B (τ, t) (x τ t)) t) :
    Continuous (fun p : X × unitInterval => x p.1 p.2) := by
  sorry

end CauchyRiemannIndex
