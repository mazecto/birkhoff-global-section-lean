import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Integral over an annulus in polar coordinates. Let `0 < a ≤ b` and let `f` be continuous on the
closed annulus `a ≤ |z| ≤ b`. Then
`∫_{a ≤ |z| < b} f = ∫ₐᵇ r ∫₀^{2π} f(r e^{iθ}) dθ dr`. -/
theorem setIntegral_annulus_eq_integral_circleMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℂ → F} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (closedBall 0 b \ ball 0 a)) :
    ∫ z in ball 0 b \ ball 0 a, f z = ∫ r in a..b, r • ∫ θ in 0..2 * π, f (circleMap 0 r θ) := by
  sorry

end FiniteEnergyPlane
