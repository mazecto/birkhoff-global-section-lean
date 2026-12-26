import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A finite-energy `J̃`-holomorphic plane `u`, read in the coordinate `z ↦ z⁻¹` at `∞`, is a
finite-energy `J̃`-holomorphic curve on the punctured unit disc, and its `dλ`-density there is
`|z|⁻⁴` times the density of `u` at `z⁻¹`. -/
theorem isFiniteEnergyCurve_comp_inv {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) :
    IsFiniteEnergyCurve H J (ball 0 1 \ {0}) (fun z => u z⁻¹) ∧
      ∀ z : ℂ, z ≠ 0 →
        dlambdaDensity H (fun z => u z⁻¹) z = (‖z‖ ^ 4)⁻¹ * dlambdaDensity H u z⁻¹ := by
  sorry

end FiniteEnergyPlane
