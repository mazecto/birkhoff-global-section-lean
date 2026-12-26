import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Set
open scoped ENNReal ContDiff

/-- If `K : ℝ^d → ℂ` is `C¹` off the origin with `|∇K(x)| ≤ B / |x|^{d+1}`, then
`∫_{|x| ≥ 2|y|} |K(x - y) - K(x)| dx ≤ C B` for every `y ≠ 0`, with `C` depending only on `d`. -/
theorem hormander_of_norm_fderiv_le (d : ℕ) :
    ∃ C : ℝ, ∀ (B : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℂ),
      ContDiffOn ℝ 1 K {0}ᶜ →
      (∀ x, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ B / ‖x‖ ^ (d + 1)) →
      ∀ y, y ≠ 0 → ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal (C * B) := by sorry

end DbarRegularity
