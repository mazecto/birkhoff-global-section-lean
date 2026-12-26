import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace JHolomorphic

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution

/-- A mollification of a bounded continuous function is bounded by three times the bound. -/
theorem norm_normed_convolution_le (ρ : ContDiffBump (0 : ℂ)) {g : ℂ → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (z : ℂ) :
    ‖(ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) z‖ ≤ 3 * M := by
  sorry

end JHolomorphic
