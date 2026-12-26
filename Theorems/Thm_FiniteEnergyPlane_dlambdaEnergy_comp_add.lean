import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `B ∈ ℂ` and `u : ℂ → V n`. For every `s ⊆ ℂ`, the `dλ`-energy of `z ↦ u (z + B)` on `s`
equals the `dλ`-energy of `u` on the translate `s + B`. -/
theorem dlambdaEnergy_comp_add {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (B : ℂ) (s : Set ℂ) :
    dlambdaEnergy H s (fun z => u (z + B)) = dlambdaEnergy H ((fun y => y + B) '' s) u := by
  sorry

end FiniteEnergyPlane
