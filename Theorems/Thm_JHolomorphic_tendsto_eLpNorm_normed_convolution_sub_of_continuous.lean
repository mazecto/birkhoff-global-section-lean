import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace JHolomorphic

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ENNReal

/-- For a continuous compactly supported `g : ℂ → E` and normalized bumps `φ n` whose outer radii
tend to `0`, the convolutions `φ n ⋆ g` converge to `g` in `L^p(ℂ)`, for every exponent `p`. -/
theorem tendsto_eLpNorm_normed_convolution_sub_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} (φ : ℕ → ContDiffBump (0 : ℂ))
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) {g : ℂ → E} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun n => eLpNorm ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] g - g) p volume)
      atTop (𝓝 0) := by
  sorry

end JHolomorphic
