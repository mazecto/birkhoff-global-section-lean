import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Pointwise nonnegativity of the energy integrands of a `J̃`-holomorphic map, with no assumption
on its energy. Let `u` avoid `0` and be `J̃`-holomorphic on `U`. For every admissible `φ` and every
`z ∈ U`, the integrand of `u*d(φ(a) λ)` and the integrand of `u*dλ` are nonnegative at `z`. -/
theorem energyDensity_nonneg_of_isJHolomorphicOn {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (u : ℂ → V n) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) (φ : ℝ → ℝ) (hφ : Admissible φ)
    {z : ℂ} (hz : z ∈ U) :
    0 ≤ energyDensity H φ u z ∧ 0 ≤ dlambdaDensity H u z := by
  sorry

end FiniteEnergyPlane
