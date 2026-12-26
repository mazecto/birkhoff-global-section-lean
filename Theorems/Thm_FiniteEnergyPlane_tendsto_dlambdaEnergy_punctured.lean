import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If the `dλ`-energy of `u` on the punctured unit disc is finite, then the `dλ`-energy of `u` on
the punctured discs `0 < ‖x‖ < r` tends to `0` as `r → 0⁺`. -/
theorem tendsto_dlambdaEnergy_punctured {n : ℕ} (H : V n → ℝ) (u : ℂ → V n)
    (hD : dlambdaEnergy H {x : ℂ | x ≠ 0 ∧ ‖x‖ < 1} u ≠ ⊤) :
    Tendsto (fun r : ℝ => dlambdaEnergy H {x : ℂ | x ≠ 0 ∧ ‖x‖ < r} u) (𝓝[>] 0) (𝓝 0) := by
  sorry

end FiniteEnergyPlane
