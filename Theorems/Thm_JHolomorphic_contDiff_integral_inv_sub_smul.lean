import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Let `E` be a complex Banach space and `h : ℂ → E` smooth with compact support. Then
`w(z) = ∫ (z - ζ)⁻¹ h(ζ) dζ` is smooth and `∂ₛw + i ∂ₜw = 2π h`, where `z = s + i t`. -/
theorem contDiff_integral_inv_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (h : ℂ → E) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ContDiff ℝ ∞ (fun z => ∫ ζ, (z - ζ)⁻¹ • h ζ) ∧
      ∀ z, fderiv ℝ (fun z => ∫ ζ, (z - ζ)⁻¹ • h ζ) z 1 +
          Complex.I • fderiv ℝ (fun z => ∫ ζ, (z - ζ)⁻¹ • h ζ) z Complex.I =
        (2 * Real.pi : ℂ) • h z := by
  sorry

end JHolomorphic
