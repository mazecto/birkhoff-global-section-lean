import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- A smooth `h` with `‖∂ₛh + J̄(z) ∂ₜh‖ ≤ M ‖h‖` near `0` is, near `0`, comparable in norm to a
holomorphic `ℂⁿ`-valued map. -/
theorem exists_holomorphic_norm_comparable_of_norm_dbar_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (hn : Module.finrank ℝ E = 2 * n) (Jbar : ℂ → E →L[ℝ] E)
    (hJbar : ContDiffOn ℝ ∞ Jbar (ball 0 1))
    (hJbar2 : ∀ z ∈ ball (0 : ℂ) 1, (Jbar z).comp (Jbar z) = -ContinuousLinearMap.id ℝ E)
    (h : ℂ → E) (hh : ContDiffOn ℝ ∞ h (ball 0 1)) (ρ M : ℝ) (hρ : 0 < ρ)
    (hM : ∀ z ∈ ball (0 : ℂ) ρ,
      ‖fderiv ℝ h z 1 + Jbar z (fderiv ℝ h z Complex.I)‖ ≤ M * ‖h z‖) :
    ∃ ε > (0 : ℝ), ∃ C : ℝ, ∃ f : ℂ → EuclideanSpace ℂ (Fin n),
      DifferentiableOn ℂ f (ball 0 ε) ∧
        ∀ z ∈ ball (0 : ℂ) ε, ‖f z‖ ≤ C * ‖h z‖ ∧ ‖h z‖ ≤ C * ‖f z‖ := by
  sorry

end JHolomorphic
