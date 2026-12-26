import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal NNReal

/-- Let `g, h ≥ 0` on an s-finite measure space and `1 < p < r`. If for every `t > 0`
`μ{g > t} ≤ (C/t) ∫_{h > t} h + (D/t)^r ∫_{h ≤ t} h^r`, then
`∫ g^p ≤ (C p/(p-1) + D^r p/(r-p)) ∫ h^p`. -/
theorem lintegral_rpow_le_of_distribution_le_two {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {g h : X → ℝ≥0∞} (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    {p r : ℝ} (hp : 1 < p) (hpr : p < r) (C D : ℝ≥0∞)
    (H : ∀ t : ℝ≥0, 0 < t → μ {x | (t : ℝ≥0∞) < g x} ≤
      C / t * ∫⁻ x, {x | (t : ℝ≥0∞) < h x}.indicator h x ∂μ +
      (D / t) ^ r * ∫⁻ x, {x | h x ≤ t}.indicator (fun x => h x ^ r) x ∂μ) :
    ∫⁻ x, g x ^ p ∂μ ≤
      (C * ENNReal.ofReal (p / (p - 1)) + D ^ r * ENNReal.ofReal (p / (r - p))) *
        ∫⁻ x, h x ^ p ∂μ := by sorry

end DbarRegularity
