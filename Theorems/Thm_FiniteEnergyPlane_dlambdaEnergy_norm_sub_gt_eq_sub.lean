import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If the total `dλ`-energy of `u : ℂ → V n` is `T`, then its `dλ`-energy outside the closed disc
`{‖x - ζ‖ ≤ ρ}` is `T` minus its `dλ`-energy on the open disc `B_ρ(ζ)`. -/
theorem dlambdaEnergy_norm_sub_gt_eq_sub {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (T : ℝ)
    (htot : dlambdaEnergy H Set.univ u = ENNReal.ofReal T) (ζ : ℂ) (ρ : ℝ) :
    dlambdaEnergy H {x | ρ < ‖x - ζ‖} u = ENNReal.ofReal T - dlambdaEnergy H (ball ζ ρ) u := by
  sorry

end FiniteEnergyPlane
