import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace DbarRegularity

open MeasureTheory Set Metric FourierTransform
open scoped ENNReal Real RealInnerProductSpace

/-- The Fourier transform of an integrable kernel with `|K(x)| ≤ B |x|^{-d}`, Hörmander constant
`B₁` and vanishing integrals over all balls `B(0, r)` is bounded by `C (B + B₁)`, with `C`
depending only on `d`. -/
theorem norm_fourier_le_of_hormander {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : EuclideanSpace ℝ (Fin d) → ℂ) (B B₁ : ℝ), 0 ≤ B₁ →
      Integrable K volume →
      (∀ x, x ≠ 0 → ‖K x‖ ≤ B / ‖x‖ ^ d) →
      (∀ y, y ≠ 0 → ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal B₁) →
      (∀ r : ℝ, 0 < r → ∫ x in ball 0 r, K x = 0) →
      ∀ ξ, ‖𝓕 K ξ‖ ≤ C * (B + B₁) := by sorry

end DbarRegularity
