import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- For measurable `h, f : ℝ^d → ℂ`,
`∫ (∫ |h(x - y)| |f(y)| dy)² dx ≤ (∫ |h|²) (∫ |f|)²`. -/
theorem lintegral_sq_lintegral_mul_le {d : ℕ} (h f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hh : AEStronglyMeasurable h volume) (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, (∫⁻ y, ‖h (x - y)‖ₑ * ‖f y‖ₑ) ^ 2
      ≤ (∫⁻ x, ‖h x‖ₑ ^ 2) * (∫⁻ y, ‖f y‖ₑ) ^ 2 := by sorry

end DbarRegularity
