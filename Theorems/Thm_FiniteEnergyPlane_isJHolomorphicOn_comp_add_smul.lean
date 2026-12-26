import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Real affine reparametrisations of the domain preserve `J`-holomorphicity. If `u` is
`J`-holomorphic on `U ⊆ ℂ`, `c ∈ ℂ` and `a ∈ ℝ`, then `w ↦ u (c + a w)` is `J`-holomorphic on
`{w | c + a w ∈ U}`, and its derivative there is `a • Du(c + a w)`. -/
theorem isJHolomorphicOn_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (U : Set ℂ) (u : ℂ → E)
    (hhol : JHolomorphic.IsJHolomorphicOn J U u) (c : ℂ) (a : ℝ) :
    JHolomorphic.IsJHolomorphicOn J {w | c + a • w ∈ U} (fun w => u (c + a • w)) ∧
      ∀ w : ℂ, c + a • w ∈ U →
        fderiv ℝ (fun w => u (c + a • w)) w = a • fderiv ℝ u (c + a • w) := by
  sorry

end FiniteEnergyPlane
