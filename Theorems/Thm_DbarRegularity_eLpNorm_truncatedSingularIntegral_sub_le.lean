import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace DbarRegularity

open MeasureTheory Set Metric
open scoped ENNReal NNReal

/-- For a kernel with `|K(x)| ≤ B |x|^{-d}` and vanishing integrals over annuli, and a compactly
supported `C¹` function `f`, the truncated singular integrals satisfy
`‖T_ε f - T_η f‖_p ≤ C η` for `0 < ε ≤ η ≤ 1`, with `C` depending on `f` (and `K`, `p`). -/
theorem eLpNorm_truncatedSingularIntegral_sub_le {d : ℕ} (hd : 0 < d)
    (K : EuclideanSpace ℝ (Fin d) → ℂ) (B : ℝ)
    (hKm : AEStronglyMeasurable K volume)
    (hK1 : ∀ x, x ≠ 0 → ‖K x‖ ≤ B / ‖x‖ ^ d)
    (hK3 : ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ → ∫ x in {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂}, K x = 0)
    (p : ℝ) (hp : 1 < p) (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ ε η : ℝ, 0 < ε → ε ≤ η → η ≤ 1 →
      eLpNorm ((fun x => ∫ y in {y | ε ≤ ‖y‖}, f (x - y) * K y) -
          (fun x => ∫ y in {y | η ≤ ‖y‖}, f (x - y) * K y)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * η) := by sorry

end DbarRegularity
