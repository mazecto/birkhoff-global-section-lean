import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace DbarRegularity

open MeasureTheory Set Metric
open scoped ENNReal NNReal

/-- For a kernel satisfying Stein's conditions (18)–(19), the operators
`f ↦ ∫ K_{ε,R}(x - y) f(y) dy` with the doubly truncated kernel `K_{ε,R} = K 1_{ε ≤ |x| < R}` are
bounded on `L^1 ∩ L^p`, `1 < p < ∞`, uniformly in `0 < ε` and `0 < R`. -/
theorem eLpNorm_doubleTruncation_le {d : ℕ} (hd : 0 < d) (K : EuclideanSpace ℝ (Fin d) → ℂ)
    (B : ℝ) (hKm : AEStronglyMeasurable K volume)
    (hK1 : ∀ x, x ≠ 0 → ‖K x‖ ≤ B / ‖x‖ ^ d)
    (hK2 : ∀ y, y ≠ 0 → ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal B)
    (hK3 : ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ → ∫ x in {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂}, K x = 0)
    (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ≥0, ∀ ε R : ℝ, 0 < ε → 0 < R → ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable f volume → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun x => ∫ y, {x | ‖x‖ < R}.indicator ({x | ε ≤ ‖x‖}.indicator K) (x - y) * f y)
          (ENNReal.ofReal p) volume ≤ A * eLpNorm f (ENNReal.ofReal p) volume := by sorry

end DbarRegularity
