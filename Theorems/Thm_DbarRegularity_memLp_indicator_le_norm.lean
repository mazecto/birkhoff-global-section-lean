import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace DbarRegularity

open MeasureTheory Set Metric
open scoped ENNReal

/-- If `|K(x)| ≤ B |x|^{-d}` for `x ≠ 0`, then `K · 1_{|x| ≥ ε}` lies in `L^q(ℝ^d)` for every
`q > 1` and `ε > 0`. -/
theorem memLp_indicator_le_norm {d : ℕ} (hd : 0 < d) (K : EuclideanSpace ℝ (Fin d) → ℂ)
    (hK : AEStronglyMeasurable K volume) (B : ℝ) (hB : ∀ x, x ≠ 0 → ‖K x‖ ≤ B / ‖x‖ ^ d)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (hq : 1 < q) :
    MemLp ({x | ε ≤ ‖x‖}.indicator K) (ENNReal.ofReal q) volume := by sorry

end DbarRegularity
