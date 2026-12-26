import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod

namespace JHolomorphic

open MeasureTheory Metric
open scoped ENNReal

/-- For a measurable `H : ℂ → [0, ∞]`, `a, c ∈ ℂ` and `r ∈ ℝ`, the integral over `z ∈ B(c, r)` of the
integral over `t ∈ (0, 1]` of `H (z + t a)` is at most the integral of `H` over `B(c, r + ‖a‖)`. -/
theorem lintegral_ball_segment_le (H : ℂ → ℝ≥0∞) (hH : Measurable H) (a c : ℂ) (r : ℝ) :
    ∫⁻ z in ball c r, ∫⁻ t in Set.Ioc (0:ℝ) 1, H (z + (t:ℂ) * a) ≤
      ∫⁻ w in ball c (r + ‖a‖), H w := by
  sorry

end JHolomorphic
