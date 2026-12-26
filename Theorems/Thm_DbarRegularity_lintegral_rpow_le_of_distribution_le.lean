import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal NNReal

/-- If `μ{g > t} ≤ (C / t) ∫_{h > t/2} h dμ` for every `t > 0`, then for every `p > 1`,
`∫ g^p dμ ≤ 2^(p-1) · C · p/(p-1) · ∫ h^p dμ`. -/
theorem lintegral_rpow_le_of_distribution_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {g h : X → ℝ≥0∞} (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) {p : ℝ}
    (hp : 1 < p) (C : ℝ≥0∞)
    (H : ∀ t : ℝ≥0, 0 < t → μ {x | (t : ℝ≥0∞) < g x} ≤
      C / t * ∫⁻ x, {x | (t : ℝ≥0∞) / 2 < h x}.indicator h x ∂μ) :
    ∫⁻ x, g x ^ p ∂μ ≤ 2 ^ (p - 1) * C * ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, h x ^ p ∂μ := by
  sorry

end DbarRegularity
