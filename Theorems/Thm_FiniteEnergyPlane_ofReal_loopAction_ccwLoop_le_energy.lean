import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Actions are bounded by the Hofer energy. Let `u` be a finite-energy `J̃`-holomorphic curve on
`ℂ \ {0}` with `a(u(z)) → -∞` as `z → 0`. Then for every `ρ > 0` the action of the counterclockwise
circle of radius `ρ` is at most the Hofer energy of `u` on `ℂ \ {0}`. -/
theorem ofReal_loopAction_ccwLoop_le_energy {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J {z | z ≠ 0} u)
    (hneg : Tendsto (fun z => aCoord H (u z)) (𝓝[≠] 0) atBot) (ρ : ℝ) (hρ : 0 < ρ) :
    ENNReal.ofReal (loopAction H u (ccwLoop ρ)) ≤ energy H {z | z ≠ 0} u := by
  sorry

end FiniteEnergyPlane
