import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Metric Set
open scoped ENNReal

/-- Off the doubled ball, convolution with a kernel satisfying the Hörmander condition maps a
mean-zero function supported in `closedBall c r` into `L¹` with norm at most `B ‖b‖₁`. -/
theorem lintegral_compl_ball_integral_mul_sub_le {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℂ)
    (hK : AEStronglyMeasurable K volume) (B : ℝ)
    (hH : ∀ y, y ≠ 0 → ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal B)
    (b : EuclideanSpace ℝ (Fin d) → ℂ) (hb : Integrable b volume) (hb0 : ∫ x, b x = 0)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hsupp : ∀ x, b x ≠ 0 → x ∈ closedBall c r) :
    ∫⁻ x in (ball c (2 * r))ᶜ, ‖∫ y, K (x - y) * b y‖ₑ ≤
      ENNReal.ofReal B * eLpNorm b 1 volume := by sorry

end DbarRegularity
