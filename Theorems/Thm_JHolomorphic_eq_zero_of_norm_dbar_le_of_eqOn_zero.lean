import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- A smooth `h : ℂ → E` satisfying, near every point, `‖∂ₛh + J̄(z) ∂ₜh‖ ≤ M ‖h‖` for a smooth
complex structure `J̄`, and vanishing on a nonempty open set, vanishes identically. -/
theorem eq_zero_of_norm_dbar_le_of_eqOn_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Jbar : ℂ → E →L[ℝ] E)
    (hJbar : ContDiff ℝ ∞ Jbar)
    (hJbar2 : ∀ z, (Jbar z).comp (Jbar z) = -ContinuousLinearMap.id ℝ E)
    (h : ℂ → E) (hh : ContDiff ℝ ∞ h)
    (hM : ∀ z₀ : ℂ, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ ball z₀ ρ,
      ‖fderiv ℝ h z 1 + Jbar z (fderiv ℝ h z Complex.I)‖ ≤ M * ‖h z‖)
    (U : Set ℂ) (hU : IsOpen U) (hne : U.Nonempty) (h0 : ∀ z ∈ U, h z = 0) :
    ∀ z, h z = 0 := by
  sorry

end JHolomorphic
