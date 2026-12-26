import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Holomorphic changes of variables preserve `J`-holomorphicity: if `g` is `J`-holomorphic on
`U`, `J(g z)² = -1` for `z ∈ U`, and `f` is complex differentiable at every point of `W` with
`f(W) ⊆ U`, then `g ∘ f` is `J`-holomorphic on `W`. -/
theorem isJHolomorphicOn_comp_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (U W : Set ℂ) (g : ℂ → E)
    (hg : JHolomorphic.IsJHolomorphicOn J U g)
    (hJ : ∀ z ∈ U, (J (g z)).comp (J (g z)) = -ContinuousLinearMap.id ℝ E) (f : ℂ → ℂ)
    (hf : ∀ z ∈ W, DifferentiableAt ℂ f z ∧ f z ∈ U) :
    JHolomorphic.IsJHolomorphicOn J W (fun z => g (f z)) := by
  sorry

end FiniteEnergyPlane
