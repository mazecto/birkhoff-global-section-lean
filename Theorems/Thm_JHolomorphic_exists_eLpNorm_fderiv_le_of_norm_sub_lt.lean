import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Compactness.Compact

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Stability of the planar `L^p` estimate for `∂ₛ + A ∂ₜ` (`A² = -1`) under perturbation of
`A`: for `1 < p` there are `δ > 0` and `C` such that for every linear `B : E → E` with
`‖B - A‖ < δ` and every compactly supported `C¹` map `g : ℂ → E`,
`‖∂ₛg‖_p + ‖∂ₜg‖_p ≤ C ‖∂ₛg + B ∂ₜg‖_p`. -/
theorem exists_eLpNorm_fderiv_le_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (A : E →L[ℝ] E)
    (hA : A.comp A = -ContinuousLinearMap.id ℝ E) :
    ∃ δ > 0, ∃ C : ℝ, ∀ B : E →L[ℝ] E, ‖B - A‖ < δ → ∀ g : ℂ → E, ContDiff ℝ 1 g →
      HasCompactSupport g →
      eLpNorm (fun z => fderiv ℝ g z 1) (ENNReal.ofReal p) volume +
          eLpNorm (fun z => fderiv ℝ g z Complex.I) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun z => fderiv ℝ g z 1 + B (fderiv ℝ g z Complex.I)) (ENNReal.ofReal p)
            volume := by
  sorry

end JHolomorphic
