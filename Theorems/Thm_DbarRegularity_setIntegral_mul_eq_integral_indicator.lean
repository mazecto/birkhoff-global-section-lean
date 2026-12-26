import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Set

/-- The truncated singular integral as a convolution with the truncated kernel. -/
theorem setIntegral_mul_eq_integral_indicator {d : ℕ} (K f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in {y | ε ≤ ‖y‖}, f (x - y) * K y =
      ∫ y, {y | ε ≤ ‖y‖}.indicator K (x - y) * f y := by sorry

end DbarRegularity
