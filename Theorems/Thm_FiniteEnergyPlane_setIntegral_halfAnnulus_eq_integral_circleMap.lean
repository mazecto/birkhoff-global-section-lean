import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped Real

/-- Integral over an upper half-annulus in polar coordinates. Let `0 < a ≤ b` and let `f : ℂ → F`
be continuous on the closed half-annulus `{a ≤ |z| ≤ b, Im z ≥ 0}`. Then
`∫_{a ≤ |z| < b, Im z > 0} f = ∫_a^b r ∫_0^π f(r e^{iθ}) dθ dr`. -/
theorem setIntegral_halfAnnulus_eq_integral_circleMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℂ → F} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im}) :
    ∫ z in {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ < b ∧ 0 < z.im}, f z =
      ∫ r in a..b, r • ∫ θ in 0..π, f (circleMap 0 r θ) := by
  sorry

end FiniteEnergyPlane
