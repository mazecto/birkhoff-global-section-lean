import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Let `I` be differentiable on `(0, S)` with `α I(s) ≤ s I'(s)` there. Then `s ↦ I(s) / s^α` is
nondecreasing on `(0, S)`. -/
theorem monotoneOn_div_rpow_of_mul_le {I I' : ℝ → ℝ} {α S : ℝ}
    (hI : ∀ s ∈ Ioo 0 S, HasDerivAt I (I' s) s)
    (hineq : ∀ s ∈ Ioo 0 S, α * I s ≤ s * I' s) :
    MonotoneOn (fun s => I s / s ^ α) (Ioo 0 S) := by
  sorry

end FiniteEnergyPlane
