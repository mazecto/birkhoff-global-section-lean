import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Convolution

/-- For a continuous compactly supported `g : ℂ → E` and any `z`, the map `ζ ↦ (z - ζ)⁻¹ • g ζ` is integrable. -/
theorem integrable_inv_sub_smul_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} (hg : Continuous g) (hgc : HasCompactSupport g) (z : ℂ) :
    Integrable (fun ζ => (z - ζ)⁻¹ • g ζ) := by
  sorry

end JHolomorphic
