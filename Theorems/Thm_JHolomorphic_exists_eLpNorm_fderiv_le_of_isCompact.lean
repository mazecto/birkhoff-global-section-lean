import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Compactness.Compact

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- The planar `L^p` estimate for `∂ₛ + J₀ ∂ₜ` holds with one constant for all `J₀` in a compact
set `S` of complex structures on `E` (`J₀² = -1`): for `1 < p` there is `C` such that
`‖∂ₛg‖_p + ‖∂ₜg‖_p ≤ C ‖∂ₛg + J₀ ∂ₜg‖_p` for every `J₀ ∈ S` and every compactly supported `C¹`
map `g : ℂ → E`. -/
theorem exists_eLpNorm_fderiv_le_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (S : Set (E →L[ℝ] E))
    (hS : IsCompact S) (hSJ : ∀ J₀ ∈ S, J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) :
    ∃ C : ℝ, ∀ J₀ ∈ S, ∀ g : ℂ → E, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm (fun z => fderiv ℝ g z 1) (ENNReal.ofReal p) volume +
          eLpNorm (fun z => fderiv ℝ g z Complex.I) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun z => fderiv ℝ g z 1 + J₀ (fderiv ℝ g z Complex.I)) (ENNReal.ofReal p)
            volume := by
  sorry

end JHolomorphic
