import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u, v : ℂ → V n` with `proj H ∘ u` differentiable, `v` nonvanishing, and
`u (A z + B) = e^{2c} v z` for all `z`, where `A ≠ 0`. If the `dλ`-energies of `u` and of `v` on
`ball 0 ρ` add up to more than the total `dλ`-energy of `u`, then `‖B‖ < ρ + ‖A‖ ρ`. -/
theorem norm_lt_of_affine_of_dlambdaEnergy_lt {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u v : ℂ → V n) (c : ℝ) (A B : ℂ) (hA : A ≠ 0)
    (hw : Differentiable ℝ (fun y => proj H (u y))) (hv0 : ∀ z, v z ≠ 0)
    (hrel : ∀ z, u (A * z + B) = Real.exp (2 * c) • v z) (ρ : ℝ)
    (hlt : dlambdaEnergy H Set.univ u <
      dlambdaEnergy H (ball 0 ρ) u + dlambdaEnergy H (ball 0 ρ) v) :
    ‖B‖ < ρ + ‖A‖ * ρ := by
  sorry

end FiniteEnergyPlane
