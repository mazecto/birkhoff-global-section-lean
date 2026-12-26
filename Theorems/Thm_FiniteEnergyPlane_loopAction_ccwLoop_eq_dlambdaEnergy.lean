import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Action of a circle equals the enclosed `dλ`-energy (Hofer 1993, p. 537). For a finite-energy
`J̃`-holomorphic plane `u` and `R > 0`, the action of the counterclockwise loop
`t ↦ proj(u(R e^{2π i t}))` equals the `dλ`-energy `∫_{B(0,R)} u*dλ` of `u` on the disc `B(0, R)`. -/
theorem loopAction_ccwLoop_eq_dlambdaEnergy {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u)
    (R : ℝ) (hR : 0 < R) :
    loopAction H u (ccwLoop R) = (dlambdaEnergy H (ball 0 R) u).toReal := by
  sorry

end FiniteEnergyPlane
