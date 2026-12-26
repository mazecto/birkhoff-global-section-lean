import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `dλ`-energy concentrated near a point tends to zero. If `s ⊆ ℂ` is measurable and the
`dλ`-energy of `u` on `s ∩ B(c, 1)` is finite, then the `dλ`-energy of `u` on `s ∩ B(c, r)` tends
to `0` as `r → 0⁺`. -/
theorem tendsto_dlambdaEnergy_inter_ball {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (s : Set ℂ)
    (hs : MeasurableSet s) (c : ℂ) (h1 : dlambdaEnergy H (s ∩ ball c 1) u ≠ ⊤) :
    Tendsto (fun r : ℝ => dlambdaEnergy H (s ∩ ball c r) u) (𝓝[>] 0) (𝓝 0) := by
  sorry

end FiniteEnergyPlane
