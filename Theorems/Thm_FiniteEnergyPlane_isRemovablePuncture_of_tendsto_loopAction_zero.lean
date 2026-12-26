import Theorems.Thm_FiniteEnergyPlane_exists_abs_aCoord_le_of_tendsto_loopAction_zero
import Theorems.Thm_FiniteEnergyPlane_isRemovablePuncture_of_abs_aCoord_le
import Definitions.Def_FiniteEnergyPlane_Setting

section


open FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * gradNorm H u z ≤ C)
    (hQ : Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 0)) :
    IsRemovablePuncture H J u 0 1 :=
  isRemovablePuncture_of_abs_aCoord_le H hH J hJ u hu
    (exists_abs_aCoord_le_of_tendsto_loopAction_zero H hH J hJ u hu hG hQ)

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- (c) Zero charge: under the gradient bound, if the loop actions tend to `0` then the puncture
is removable. -/
theorem isRemovablePuncture_of_tendsto_loopAction_zero {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * gradNorm H u z ≤ C)
    (hQ : Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 0)) :
    IsRemovablePuncture H J u 0 1 := by
  first
  | exact _root_.solution H hH J hJ u hu hG hQ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
