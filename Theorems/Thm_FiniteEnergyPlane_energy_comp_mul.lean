import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `A ∈ ℂ` be nonzero and let `u : ℂ → V n` be such that `aCoord H ∘ u` and `proj H ∘ u` are
differentiable. For every measurable `s ⊆ ℂ`, Hofer's energy of `z ↦ u (A z)` on `s` equals Hofer's
energy of `u` on the image `A · s`. -/
theorem energy_comp_mul {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (A : ℂ) (hA : A ≠ 0)
    (ha : Differentiable ℝ (fun y => aCoord H (u y)))
    (hw : Differentiable ℝ (fun y => proj H (u y))) (s : Set ℂ) (hs : MeasurableSet s) :
    energy H s (fun z => u (A * z)) = energy H ((fun y => A * y) '' s) u := by
  sorry

end FiniteEnergyPlane
