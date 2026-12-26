import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `ζ : ℂ → ℂ` be smooth with `|∂ₛζ + i ∂ₜζ| ≤ M |ζ|` locally, without zeros on `‖z‖ ≥ R`, and
with winding number `k ≤ 0` along the counterclockwise circle of radius `R`. Then `ζ` vanishes
identically or has no zeros. -/
theorem forall_eq_zero_or_forall_ne_zero_of_hasLoopWind_nonpos (ζ : ℂ → ℂ)
    (hζ : ContDiff ℝ ∞ ζ)
    (hM : ∀ z₀ : ℂ, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ ball z₀ ρ,
      ‖fderiv ℝ ζ z 1 + Complex.I * fderiv ℝ ζ z Complex.I‖ ≤ M * ‖ζ z‖)
    (R : ℝ) (hR : 0 < R) (hnon : ∀ z, R ≤ ‖z‖ → ζ z ≠ 0) (k : ℤ) (hk0 : k ≤ 0)
    (hk : HasLoopWind (fun t => ζ (ccwLoop R t)) k) :
    (∀ z, ζ z = 0) ∨ ∀ z, ζ z ≠ 0 := by
  sorry

end FiniteEnergyPlane
