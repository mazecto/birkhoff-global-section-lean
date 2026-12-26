import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The restriction of a finite-energy curve on `U` to a subset `W ⊆ U` is a finite-energy curve
on `W`, with Hofer energy and `dλ`-energy on `W` at most those on `U`. -/
theorem isFiniteEnergyCurve_mono {n : ℕ} (H : V n → ℝ) (J : V n → V n →L[ℝ] V n) (U W : Set ℂ)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (hWU : W ⊆ U) :
    IsFiniteEnergyCurve H J W u ∧ energy H W u ≤ energy H U u ∧
      dlambdaEnergy H W u ≤ dlambdaEnergy H U u := by
  sorry

end FiniteEnergyPlane
