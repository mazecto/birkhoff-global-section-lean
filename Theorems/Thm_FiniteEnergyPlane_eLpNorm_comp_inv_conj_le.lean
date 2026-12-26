import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

/-- Composition with `z ↦ (conj z)⁻¹` maps `L^p(ball 0 1)` boundedly into `L^p` of the annulus
`1 < ‖z‖ < 2`: `‖g ∘ σ‖_{L^p(1<|z|<2)} ≤ 16 ‖g‖_{L^p(|z|<1)}` for every `g` and `1 ≤ p < ∞`. -/
theorem eLpNorm_comp_inv_conj_le {F : Type*} [NormedAddCommGroup F] (g : ℂ → F) (p : ℝ)
    (hp : 1 ≤ p) :
    eLpNorm (fun z => g (starRingEnd ℂ z)⁻¹) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) ≤
      16 * eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  sorry

end FiniteEnergyPlane
