import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A finite-energy `J̃`-holomorphic curve on the exterior region `{|z| > R}`, read in the
coordinate `z ↦ z⁻¹`, is a finite-energy `J̃`-holomorphic curve on the punctured disc
`B(0, ρ) \ {0}` whenever `ρ > 0` and `R ρ ≤ 1`, and its `dλ`-density at `z` is `|z|⁻⁴` times the
density of `u` at `z⁻¹`. This is the domain version of `isFiniteEnergyCurve_comp_inv`, which treats
planes (`U = ℂ`). -/
theorem isFiniteEnergyCurve_comp_inv_exterior {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (R ρ : ℝ) (hρ : 0 < ρ) (hRρ : R * ρ ≤ 1) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J {z | R < ‖z‖} u) :
    IsFiniteEnergyCurve H J (ball 0 ρ \ {0}) (fun z => u z⁻¹) ∧
      ∀ z : ℂ, z ≠ 0 → R < ‖z⁻¹‖ →
        dlambdaDensity H (fun z => u z⁻¹) z = (‖z‖ ^ 4)⁻¹ * dlambdaDensity H u z⁻¹ := by
  sorry

end FiniteEnergyPlane
