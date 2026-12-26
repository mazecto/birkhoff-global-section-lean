import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If the total `dλ`-energy of `u : ℂ → V n` is finite, then so is its `dλ`-energy on every set. -/
theorem dlambdaEnergy_ne_top_of_univ_eq_ofReal {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (T : ℝ)
    (htot : dlambdaEnergy H Set.univ u = ENNReal.ofReal T) (s : Set ℂ) :
    dlambdaEnergy H s u ≠ ⊤ := by
  sorry

end FiniteEnergyPlane
