import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace JHolomorphic

open MeasureTheory Metric
open scoped ENNReal

/-- For a strongly measurable `G : ℂ → E`, `a, c ∈ ℂ`, `r ∈ ℝ` and `1 ≤ q ≤ ∞`, the average
`z ↦ ∫₀¹ G (z + t a) dt` has `L^q(B(c, r))` norm at most the `L^q(B(c, r + ‖a‖))` norm of `G`. -/
theorem eLpNorm_segment_average_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℂ → E} (hG : StronglyMeasurable G) {q : ℝ≥0∞} (hq : 1 ≤ q) (a c : ℂ) (r : ℝ) :
    eLpNorm (fun z => ∫ t in (0:ℝ)..1, G (z + (t:ℂ) * a)) q (volume.restrict (ball c r)) ≤
      eLpNorm G q (volume.restrict (ball c (r + ‖a‖))) := by
  sorry

end JHolomorphic
