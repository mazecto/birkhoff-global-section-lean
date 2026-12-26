import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Zero charge bounds the symplectization coordinate: under the gradient bound, if the loop
actions tend to `0` then `a ∘ u` is bounded on a punctured neighbourhood of the puncture. -/
theorem exists_abs_aCoord_le_of_tendsto_loopAction_zero {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * gradNorm H u z ≤ C)
    (hQ : Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ A : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → |aCoord H (u z)| ≤ A := by
  sorry

end FiniteEnergyPlane
