import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `A ∈ ℂ` be nonzero and let `u : ℂ → V n` be such that `proj H ∘ u` is differentiable. For
every measurable `s ⊆ ℂ`, the `dλ`-energy of `z ↦ u (A z)` on `s` equals the `dλ`-energy of `u` on
the image `A · s`. -/
theorem dlambdaEnergy_comp_mul {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (A : ℂ) (hA : A ≠ 0)
    (hw : Differentiable ℝ (fun y => proj H (u y))) (s : Set ℂ) (hs : MeasurableSet s) :
    dlambdaEnergy H s (fun z => u (A * z)) = dlambdaEnergy H ((fun y => A * y) '' s) u := by
  sorry

end FiniteEnergyPlane
