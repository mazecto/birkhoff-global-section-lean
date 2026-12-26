import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Set Metric
open scoped ENNReal

/-- Truncating a kernel with `|K(x)| ≤ B |x|^{-d}` to `{|x| ≥ r}` changes its Hörmander integral
`∫_{|x| ≥ 2|y|} |K(x - y) - K(x)| dx` by at most `C B`, with `C` depending only on `d`. -/
theorem lintegral_indicator_sub_le {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : EuclideanSpace ℝ (Fin d) → ℂ) (B : ℝ),
      (∀ x, x ≠ 0 → ‖K x‖ ≤ B / ‖x‖ ^ d) → ∀ r : ℝ, 0 < r → ∀ y : EuclideanSpace ℝ (Fin d),
        ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖},
            ‖{x | r ≤ ‖x‖}.indicator K (x - y) - {x | r ≤ ‖x‖}.indicator K x‖ₑ ≤
          (∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ) + ENNReal.ofReal (C * B) := by sorry

end DbarRegularity
