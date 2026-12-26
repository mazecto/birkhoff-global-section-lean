import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- (a) The loop actions `Q(ρ) = ∫ u*λ` over the clockwise circles of radius `ρ` converge as
`ρ → 0⁺` (Stokes: `ρ ↦ Q(ρ)` is monotone, as the difference of two actions is the nonnegative
`dλ`-energy of an annulus, and bounded by the Hofer energy). -/
theorem exists_tendsto_loopAction_cwLoop {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) :
    ∃ Q : ℝ, Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 Q) := by
  sorry

end FiniteEnergyPlane
