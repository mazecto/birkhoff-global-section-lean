import Definitions.Def_FiniteEnergyPlane_QMember

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Regularity of the plane maps of weighted cylinder solutions, for an arbitrary smooth almost complex structure.
There is a radius `ε > 0`, depending only on `ρ` and the weights, such that for every almost complex structure `Jbar`
on `ℂ × ball 0 ρ` and every unknown `x` with `‖x‖ < ε`: if the pointwise expression `qPoint Jbar χT χN β x` vanishes almost
everywhere on the cylinder, then the plane map `qMember χT χN β x` is smooth, `Jbar`-holomorphic on `ℂ`, and has values
in `ℂ × ball 0 ρ`. -/
theorem exists_contDiff_qMember_of_ae_qPoint_eq_zero (ρ : ℝ) (hρ : 0 < ρ) (δ a : ℝ) (hδ : δ < 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π a) (hχN : IsSlopeWeight χN π δ) (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ∀ Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      JHolomorphic.IsAlmostComplexOn Jbar (univ ×ˢ ball (0 : ℂ) ρ) →
      ∀ x ∈ ball (0 : QDom) ε, (∀ᵐ q ∂cylMeasure, qPoint Jbar χT χN β x q = 0) →
        ContDiff ℝ ∞ (qMember χT χN β x) ∧
          JHolomorphic.IsJHolomorphicOn Jbar univ (qMember χT χN β x) ∧
          ∀ z, (qMember χT χN β x z).2 ∈ ball (0 : ℂ) ρ := by
  sorry

end FiniteEnergyPlane
