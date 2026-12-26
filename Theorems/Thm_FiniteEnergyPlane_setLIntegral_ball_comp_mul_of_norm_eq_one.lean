import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Isometry

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

/-- For `c ∈ ℂ` with `|c| = 1`, every radius `r` and every `F : ℂ → [0, ∞]`,
`∫_{|z|<r} F(c z) dz = ∫_{|z|<r} F(z) dz` (Lebesgue measure on `ℂ`). -/
theorem setLIntegral_ball_comp_mul_of_norm_eq_one (c : ℂ) (hc : ‖c‖ = 1) (r : ℝ)
    (F : ℂ → ℝ≥0∞) :
    ∫⁻ z in ball (0 : ℂ) r, F (c * z) = ∫⁻ z in ball (0 : ℂ) r, F z := by
  sorry

end FiniteEnergyPlane
