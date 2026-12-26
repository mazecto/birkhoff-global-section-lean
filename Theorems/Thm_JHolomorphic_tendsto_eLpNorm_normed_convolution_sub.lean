import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace JHolomorphic

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ENNReal

/-- For `1 ≤ p < ∞`, `f ∈ L^p(ℂ; E)` and normalized bumps `φ n` whose outer radii tend to `0`,
the convolutions `φ n ⋆ f` converge to `f` in `L^p(ℂ)`. -/
theorem tendsto_eLpNorm_normed_convolution_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (φ : ℕ → ContDiffBump (0 : ℂ)) (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    {f : ℂ → E} (hf : MemLp f p volume) :
    Tendsto (fun n => eLpNorm ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f - f) p volume)
      atTop (𝓝 0) := by
  sorry

end JHolomorphic
