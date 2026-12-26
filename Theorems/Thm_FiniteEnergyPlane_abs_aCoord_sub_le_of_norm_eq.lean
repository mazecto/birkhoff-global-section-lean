import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Bounded oscillation of the symplectization coordinate on circles about the puncture: under
the gradient bound `‖z‖ · |∇u(z)| ≤ C` on `0 < ‖z‖ < r`, any two points `z, z'` on the same circle
`‖z'‖ = ‖z‖ < min r 1` satisfy `|a(u(z)) - a(u(z'))| ≤ 6πC`. -/
theorem abs_aCoord_sub_le_of_norm_eq {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (r C : ℝ)
    (hG : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * gradNorm H u z ≤ C)
    (z z' : ℂ) (hz : z ≠ 0) (hzr : ‖z‖ < r) (hz1 : ‖z‖ < 1) (hzz' : ‖z'‖ = ‖z‖) :
    |aCoord H (u z) - aCoord H (u z')| ≤ 6 * π * C := by
  sorry

end FiniteEnergyPlane
