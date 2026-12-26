import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `dλ`-energy of an annulus. Let `u` be a finite-energy `J̃`-holomorphic curve on an open set
`U` containing the closed annulus `a ≤ |z| ≤ b`, `0 < a ≤ b`. Then the action of the counterclockwise
circle of radius `a` is at most that of radius `b`, and the `dλ`-energy of `u` on `{a ≤ |z| < b}` is
their difference. -/
theorem loopAction_le_and_dlambdaEnergy_annulus_eq {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hsub : ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → z ∈ U) :
    loopAction H u (ccwLoop a) ≤ loopAction H u (ccwLoop b) ∧
      dlambdaEnergy H (ball 0 b \ ball 0 a) u =
        ENNReal.ofReal (loopAction H u (ccwLoop b) - loopAction H u (ccwLoop a)) := by
  sorry

end FiniteEnergyPlane
