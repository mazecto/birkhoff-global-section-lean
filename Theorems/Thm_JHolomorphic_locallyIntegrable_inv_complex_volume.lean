import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Complex.Basic

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

/-- The function `t ↦ t⁻¹` on `ℂ` is locally integrable for Lebesgue measure. -/
theorem locallyIntegrable_inv_complex_volume :
    LocallyIntegrable (fun t : ℂ => t⁻¹) volume := by
  sorry

end JHolomorphic
