import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace JHolomorphic

open MeasureTheory Filter
open scoped Convolution ENNReal

/-- Mollification with a normed bump function does not increase `L^p` norms (`1 ≤ p < ∞`). -/
theorem eLpNorm_normed_convolution_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ContDiffBump (0 : ℂ)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {g : ℂ → E}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) p volume ≤
      eLpNorm g p volume := by
  sorry

end JHolomorphic
