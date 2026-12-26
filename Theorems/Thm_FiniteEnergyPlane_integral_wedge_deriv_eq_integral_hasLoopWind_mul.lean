import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory

/-- Green's formula for a closed curve with self-intersections. Let `X` be a compactly supported `C¹`
vector field on `ℂ = ℝ²` and `c` a `C¹` loop, and let `W z` be the winding number of `c` around `z`
for every `z` off the loop. Then the flux `∫₀¹ (X₁ c₂' - X₂ c₁') dt` of `X` through `c` equals
`∫ W(z) (div X)(z)` over the plane. -/
theorem integral_wedge_deriv_eq_integral_hasLoopWind_mul (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (W : ℂ → ℤ)
    (hW : ∀ z, (∀ t, c t ≠ z) → HasLoopWind (fun t => c t - z) (W z)) :
    ∫ t in (0 : ℝ)..1, ((X (c t)).re * (deriv c t).im - (X (c t)).im * (deriv c t).re) =
      ∫ z, (W z : ℝ) * ((fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) := by
  sorry

end FiniteEnergyPlane
