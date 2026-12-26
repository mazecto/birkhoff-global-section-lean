import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Action of a circle bounding a disk in the domain. Let `u` be a finite-energy `J̃`-holomorphic curve on an open
set `U` containing the closed disk of radius `ρ > 0` about `z₀`. Then the action of `u` along the counterclockwise
circle of radius `ρ` about `z₀` equals the `dλ`-energy of `u` on the open disk. -/
theorem loopAction_add_ccwLoop_eq_dlambdaEnergy_of_closedBall_subset {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hsub : closedBall z₀ ρ ⊆ U) :
    loopAction H u (fun t => z₀ + ccwLoop ρ t) = (dlambdaEnergy H (ball z₀ ρ) u).toReal := by
  sorry

end FiniteEnergyPlane
