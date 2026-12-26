import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace JHolomorphic

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution

/-- The support of a mollification lies in the `rOut`-thickening of the support. -/
theorem tsupport_normed_convolution_subset (ρ : ContDiffBump (0 : ℂ)) (g : ℂ → ℝ) :
    tsupport (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) ⊆ cthickening ρ.rOut (tsupport g) := by
  sorry

end JHolomorphic
