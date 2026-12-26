import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Translations in the `ℝ`-direction depend continuously on the shift in `C^∞_loc`: if `u` is
smooth and `cₖ → c`, then `shiftA cₖ u → shiftA c u` in `C^∞_loc` on every set `O ⊆ ℂ`. -/
theorem tendstoCInftyLocOn_shiftA {n : ℕ} (u : ℂ → V n) (hu : ContDiff ℝ ∞ u)
    (c : ℕ → ℝ) (c₀ : ℝ) (hc : Tendsto c atTop (𝓝 c₀)) (O : Set ℂ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) u) (shiftA c₀ u) O := by
  sorry

end FiniteEnergyPlane
