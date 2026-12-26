import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- For measurable `H : ℂ → [0, ∞]`, `x ∈ ℂ` and `t > 0`,
`∫ H(x + t (z - x)) dz = t⁻² ∫ H(z) dz` (Lebesgue measure on `ℂ`). -/
theorem lintegral_comp_add_smul_sub (H : ℂ → ℝ≥0∞) (hH : Measurable H) (x : ℂ) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ z, H (x + t • (z - x)) = ENNReal.ofReal (t ^ 2)⁻¹ * ∫⁻ z, H z := by
  sorry

end FiniteEnergyPlane
