import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `g` be smooth on the open set `U ⊆ ℂ` with `|∂ₛg + i ∂ₜg| ≤ M |g|` on `U`, and let `z₀ ∈ U`
be an accumulation point of the zeros of `g`. Then `g` vanishes identically near `z₀`. -/
theorem eventually_eq_zero_of_norm_dbar_le (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (M : ℝ)
    (hM : ∀ z ∈ U, ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) (hacc : ∃ᶠ z in 𝓝[≠] z₀, g z = 0) :
    ∀ᶠ z in 𝓝 z₀, g z = 0 := by
  sorry

end FiniteEnergyPlane
