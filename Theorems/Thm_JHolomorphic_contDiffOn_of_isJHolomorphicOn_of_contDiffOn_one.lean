import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open scoped ContDiff

/-- Smoothness of `C¹` pseudoholomorphic maps. Let `J` be a smooth almost complex structure on an
open set `O` of a finite-dimensional real vector space `E`, and `U ⊆ ℂ` open. If `u` is `C¹` on
`U`, `J`-holomorphic on `U` and maps `U` into `O`, then `u` is `C^∞` on `U`. -/
theorem contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u U) (hhol : IsJHolomorphicOn J U u) (hmaps : Set.MapsTo u U O) :
    ContDiffOn ℝ ∞ u U := by
  sorry

end JHolomorphic
