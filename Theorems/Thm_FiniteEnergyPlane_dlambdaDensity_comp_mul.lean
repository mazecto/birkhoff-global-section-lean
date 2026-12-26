import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `dλ`-density of `z ↦ u (A z)` at `z` is `|A|²` times the `dλ`-density of `u` at `A z`. -/
theorem dlambdaDensity_comp_mul {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (A z : ℂ)
    (hw : DifferentiableAt ℝ (fun y => proj H (u y)) (A * z)) :
    dlambdaDensity H (fun z => u (A * z)) z = Complex.normSq A * dlambdaDensity H u (A * z) := by
  sorry

end FiniteEnergyPlane
