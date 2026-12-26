import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- For a finite-energy `J̃`-holomorphic plane `u`, the action of `u` along the counterclockwise circle
of radius `ρ` about any center `z₀` equals the `dλ`-energy of `u` on the disk of radius `ρ` about `z₀`. -/
theorem loopAction_add_ccwLoop_eq_dlambdaEnergy {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u) (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    loopAction H u (fun t => z₀ + ccwLoop ρ t) = (dlambdaEnergy H (ball z₀ ρ) u).toReal := by
  sorry

end FiniteEnergyPlane
