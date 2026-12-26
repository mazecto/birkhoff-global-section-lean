import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace JHolomorphic

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution

/-- Let `p > 2`. If `Y : ℂ → E` has compact support, lies in `L^p(ℂ)` and has weak partial
derivatives on `ℂ` in `L^p(ℂ)`, then for normalized bumps `φ n` whose outer radii tend to `0`
the convolutions `φ n ⋆ Y` form a uniformly Cauchy sequence on `ℂ`. -/
theorem uniformCauchySeqOn_normed_convolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (φ : ℕ → ContDiffBump (0 : ℂ)) (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    {Y Ys Yt : ℂ → E} (hYc : HasCompactSupport Y) (hY : MemLp Y (ENNReal.ofReal p) volume)
    (h : HasWeakPartialsOn Set.univ Y Ys Yt) (hs : MemLp Ys (ENNReal.ofReal p) volume)
    (ht : MemLp Yt (ENNReal.ofReal p) volume) :
    UniformCauchySeqOn (fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] Y) atTop Set.univ := by
  sorry

end JHolomorphic
