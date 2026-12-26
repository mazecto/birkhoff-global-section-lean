import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace JHolomorphic

open MeasureTheory Filter Metric ContinuousLinearMap
open scoped ContDiff Convolution

/-- If `uₛ`, `uₜ` are weak partial derivatives on all of `ℂ` of a locally integrable
`u : ℂ → E`, then the partial derivatives of the mollification `ρ ⋆ u` are the
mollifications `ρ ⋆ uₛ` and `ρ ⋆ uₜ`. -/
theorem fderiv_normed_convolution_eq_of_hasWeakPartialsOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ρ : ContDiffBump (0 : ℂ)) {u us ut : ℂ → E}
    (h : HasWeakPartialsOn Set.univ u us ut) (hu : LocallyIntegrable u volume) (z : ℂ) :
    fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u) z 1 =
        (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] us) z ∧
      fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u) z Complex.I =
        (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] ut) z := by
  sorry

end JHolomorphic
