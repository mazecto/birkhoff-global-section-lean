import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` be a fast finite-energy plane and `0 ≤ r₁ < r₂`. If the `dλ`-energy of `u` on
`{z | r₁ < ‖z‖}` is finite, then the `dλ`-energy of `u` on `{z | r₂ < ‖z‖}` is strictly smaller. -/
theorem dlambdaEnergy_lt_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (r₁ r₂ : ℝ) (h₁ : 0 ≤ r₁) (h₁₂ : r₁ < r₂)
    (hfin : dlambdaEnergy H {z | r₁ < ‖z‖} u ≠ ⊤) :
    dlambdaEnergy H {z | r₂ < ‖z‖} u < dlambdaEnergy H {z | r₁ < ‖z‖} u := by
  sorry

end FiniteEnergyPlane
