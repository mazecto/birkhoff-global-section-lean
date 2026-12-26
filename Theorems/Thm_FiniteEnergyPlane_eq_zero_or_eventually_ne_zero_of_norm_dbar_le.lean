import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- On a preconnected open set, a smooth `g` with `|∂ₛg + i ∂ₜg| ≤ M |g|` either vanishes
identically or has only isolated zeros. -/
theorem eq_zero_or_eventually_ne_zero_of_norm_dbar_le (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hg : ContDiffOn ℝ ∞ g U) (M : ℝ)
    (hM : ∀ z ∈ U, ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
  sorry

end FiniteEnergyPlane
