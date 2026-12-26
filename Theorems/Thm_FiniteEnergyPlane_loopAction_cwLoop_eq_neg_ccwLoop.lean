import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `proj ∘ u` is smooth on an open set containing the circle of radius `ρ` about `0`, the action
of the clockwise loop is minus the action of the counterclockwise loop. -/
theorem loopAction_cwLoop_eq_neg_ccwLoop {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) {U : Set ℂ}
    (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ (fun z => proj H (u z)) U) (ρ : ℝ)
    (hρ : ∀ θ, circleMap 0 ρ θ ∈ U) :
    loopAction H u (cwLoop 0 ρ) = -loopAction H u (ccwLoop ρ) := by
  sorry

end FiniteEnergyPlane
