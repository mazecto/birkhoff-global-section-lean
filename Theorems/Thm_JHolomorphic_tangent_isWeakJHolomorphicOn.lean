import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory
open scoped ContDiff

/-- Let `p > 2` and let `J` be a smooth almost complex structure on an open set `O ⊆ E`. A
`W^{1,p}_loc` solution `u` of `∂ₛu + J(u) ∂ₜu = 0` on an open set `U ⊆ ℂ`, continuous with
values in `O`, is differentiable and `J`-holomorphic at every point of `U`, and the map
`z ↦ (u(z), ∂ₛu(z))` is a `W^{1,p}_loc` solution on `U` for the tangent almost complex structure
`J^T(x, y)(a, b) = (J(x) a, J(x) b + DJ(x)[y] a)` on `O × E`. -/
theorem tangent_isWeakJHolomorphicOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → E) (hu : IsWeakJHolomorphicOn p J O U u) :
    IsJHolomorphicOn J U u ∧
      IsWeakJHolomorphicOn p
        (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
          ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
            (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
        (O ×ˢ Set.univ) U (fun z => (u z, fderiv ℝ u z 1)) := by
  sorry

end JHolomorphic
