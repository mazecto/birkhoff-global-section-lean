import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Interior regularity for linear Cauchy–Riemann equations with smooth coefficients. Let `U ⊆ ℂ` be
open, `A` a smooth family of real-linear maps of `ℂ` on `U`, and `f` a `C¹` solution of
`∂ₛf + i ∂ₜf + A f = 0` on `U`. Then `f` is smooth on `U`. -/
theorem contDiffOn_of_dbar_add_clm_eq_zero (U : Set ℂ) (hU : IsOpen U) (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A U) (f : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f U)
    (heq : ∀ z ∈ U, fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z) = 0) :
    ContDiffOn ℝ ∞ f U := by
  sorry

end FiniteEnergyPlane
