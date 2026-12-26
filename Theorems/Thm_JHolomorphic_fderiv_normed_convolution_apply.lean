import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace JHolomorphic

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution

/-- Directional derivatives of a mollified `C¹` function are mollified directional derivatives. -/
theorem fderiv_normed_convolution_apply (ρ : ContDiffBump (0 : ℂ)) (φ : ℂ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (z v : ℂ) :
    fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] φ) z v =
      (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] fun x => fderiv ℝ φ x v) z := by
  sorry

end JHolomorphic
