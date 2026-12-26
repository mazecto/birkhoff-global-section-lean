import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `x` is less than the total `dλ`-energy of `u`, then `x` is less than the `dλ`-energy of `u`
on some disc `ball 0 ρ` with `ρ ≥ 0`. -/
theorem exists_radius_lt_dlambdaEnergy_ball {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (x : ℝ≥0∞)
    (hx : x < dlambdaEnergy H Set.univ u) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ x < dlambdaEnergy H (ball 0 ρ) u := by
  sorry

end FiniteEnergyPlane
