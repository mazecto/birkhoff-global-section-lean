import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- (e) The sign of the charge: under the gradient bound, `a(u(z)) → +∞` as `z → 0` if `Q > 0`
and `a(u(z)) → -∞` if `Q < 0`. -/
theorem tendsto_aCoord_of_tendsto_loopAction {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * gradNorm H u z ≤ C)
    (Q : ℝ) (hQ : Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 Q)) :
    (0 < Q → Tendsto (fun z => aCoord H (u z)) (𝓝[≠] 0) atTop) ∧
      (Q < 0 → Tendsto (fun z => aCoord H (u z)) (𝓝[≠] 0) atBot) := by
  sorry

end FiniteEnergyPlane
