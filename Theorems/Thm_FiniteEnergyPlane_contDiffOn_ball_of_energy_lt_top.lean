import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Regularity at a puncture (Zinger, *Notes on J-holomorphic maps*, Proposition 4.8). Let `J` be a
smooth almost complex structure on an open set `O ⊆ E`. A map `v` that is continuous on the unit disc
with values in `O`, smooth and `J`-holomorphic on the punctured disc, and of finite Dirichlet energy
`∫ ‖Dv‖²` on the punctured disc, is smooth and `J`-holomorphic on the whole disc. -/
theorem contDiffOn_ball_of_energy_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (v : ℂ → E) (hc : ContinuousOn v (ball 0 1))
    (hv : ContDiffOn ℝ ∞ v (ball 0 1 \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ {0}) v)
    (hmaps : Set.MapsTo v (ball 0 1) O)
    (hE : ∫⁻ z in ball 0 1 \ {0}, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) < ⊤) :
    ContDiffOn ℝ ∞ v (ball 0 1) ∧ JHolomorphic.IsJHolomorphicOn J (ball 0 1) v := by
  sorry

end FiniteEnergyPlane
