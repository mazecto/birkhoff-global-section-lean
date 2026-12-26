import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- For every smooth `ψ : ℂ → ℝ` there is a function `H` that is smooth on the closed unit disk,
holomorphic in the open disk, and has imaginary part `ψ` on the unit circle. -/
theorem exists_holomorphic_im_eq_on_sphere (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H (closedBall 0 1) ∧ DifferentiableOn ℂ H (ball 0 1) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (H ζ).im = ψ ζ := by
  sorry

end FiniteEnergyPlane
