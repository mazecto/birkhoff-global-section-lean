import Definitions.Def_DbarRegularity_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace DbarRegularity

open MeasureTheory Set Metric
open scoped ENNReal

/-- `L^p` norm by testing: if `|∫ h g| ≤ M ‖g‖_q` (with `1/p + 1/q = 1`, `1 < p < ∞`) for every
`g : ℝ^d → ℂ` lying in every `L^r`, `1 ≤ r ≤ ∞`, then `‖h‖_p ≤ M`. -/
theorem eLpNorm_le_of_forall_enorm_integral_mul_le {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : AEStronglyMeasurable h volume) {p q : ℝ} (hp : 1 < p) (hq : q = p / (p - 1))
    (M : ℝ≥0∞)
    (H : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, (∀ r : ℝ≥0∞, 1 ≤ r → MemLp g r volume) →
      ‖∫ x, h x * g x‖ₑ ≤ M * eLpNorm g (ENNReal.ofReal q) volume) :
    eLpNorm h (ENNReal.ofReal p) volume ≤ M := by sorry

end DbarRegularity
