import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- The tangent lift of a pseudoholomorphic map: if `u` is a `C²` `J`-holomorphic map on an open
set `U ⊆ ℂ` with values in `O`, where `J` is a smooth almost complex structure on `O`, then for
every direction `e ∈ ℂ` the map `z ↦ (u(z), Du(z) e)` is holomorphic for the tangent structure
`J^T(x, y)(a, b) = (J(x) a, J(x) b + DJ(x)[y] a)` on `O × E`. -/
theorem isJHolomorphicOn_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E)
    (hu : ContDiffOn ℝ 2 u U) (hhol : IsJHolomorphicOn J U u) (hmaps : Set.MapsTo u U O)
    (e : ℂ) :
    IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      U (fun z => (u z, fderiv ℝ u z e)) := by
  sorry

end JHolomorphic
