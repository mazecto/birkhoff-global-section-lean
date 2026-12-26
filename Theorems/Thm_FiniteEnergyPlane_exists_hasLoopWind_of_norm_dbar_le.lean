import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `g` be smooth on the open set `U ⊆ ℂ` with `|∂ₛg + i ∂ₜg| ≤ M |g|` on `U`, and let `z₀ ∈ U` be
the only zero of `g` in `U`. Then there are `m ≥ 1` and `r > 0` such that `g` has winding number `m`
along every counterclockwise circle `t ↦ z₀ + ρ e^{2πit}`, `0 < ρ < r`. -/
theorem exists_hasLoopWind_of_norm_dbar_le (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (M : ℝ)
    (hM : ∀ z ∈ U, ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) (hg₀ : g z₀ = 0) (hiso : ∀ z ∈ U, g z = 0 → z = z₀) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => g (z₀ + ccwLoop ρ t)) m := by
  sorry

end FiniteEnergyPlane
