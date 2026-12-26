import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `U ⊆ ℂ` be open and preconnected, and let `g` be smooth on `U` with `|∂ₛg + i ∂ₜg| ≤ M |g|` near
every point of `U`, where `M` may depend on the point. Then `g` vanishes identically on `U` or has only
isolated zeros there. -/
theorem eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le (g : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hg : ContDiffOn ℝ ∞ g U)
    (hM : ∀ z₀ ∈ U, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ U ∩ ball z₀ ρ,
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
  sorry

end FiniteEnergyPlane
