import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Convolution

/-- Vector-valued Pompeiu formula: for `h : ℂ → E` of class `C¹` with compact support, `∫ (z - ζ)⁻¹ • (∂ₛh + i ∂ₜh)(ζ) dζ = 2π h(z)`. -/
theorem integral_inv_sub_smul_dbar_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (h : ℂ → E) (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (z : ℂ)
    (hint : Integrable (fun ζ => (z - ζ)⁻¹ • (fderiv ℝ h ζ 1 + Complex.I • fderiv ℝ h ζ Complex.I))) :
    ∫ ζ, (z - ζ)⁻¹ • (fderiv ℝ h ζ 1 + Complex.I • fderiv ℝ h ζ Complex.I) =
      (2 * Real.pi : ℂ) • h z := by
  sorry

end JHolomorphic
