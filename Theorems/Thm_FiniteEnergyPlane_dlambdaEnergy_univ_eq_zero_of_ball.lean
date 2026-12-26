import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If the `dλ`-energy of `w` vanishes on every disc `ball 0 R`, then the `dλ`-energy of `w` on all
of `ℂ` vanishes. -/
theorem dlambdaEnergy_univ_eq_zero_of_ball {n : ℕ} (H : V n → ℝ) (w : ℂ → V n)
    (h0 : ∀ R : ℝ, dlambdaEnergy H (ball 0 R) w = 0) : dlambdaEnergy H Set.univ w = 0 := by
  sorry

end FiniteEnergyPlane
