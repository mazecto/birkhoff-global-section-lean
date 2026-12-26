import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory
open scoped ContDiff

/-- The tangent almost complex structure: if `J` is a smooth almost complex structure on the open
set `O ⊆ E`, then `J^T(x, y)(a, b) = (J(x) a, J(x) b + DJ(x)[y] a)` is a smooth almost complex
structure on `O × E ⊆ E × E`. -/
theorem isAlmostComplexOn_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) :
    IsAlmostComplexOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      (O ×ˢ Set.univ) := by
  sorry

end JHolomorphic
