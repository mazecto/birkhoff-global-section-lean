import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Measurability of pointwise directional derivatives.** Let `f : α → W → F` with `W, F` real
normed spaces, and `w, v : α → W`. Suppose `f z` is differentiable at `w z` for a.e. `z`, the map
`z ↦ f z (w z)` is a.e. strongly measurable, and so is `z ↦ f z (w z + (n + 1)⁻¹ • v z)` for all
large `n`. Then `z ↦ Df_z(w z)(v z)` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_fderiv_apply {α W F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → W → F) (w v : α → W) (hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ (f z) (w z))
    (hq : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (fun z => f z (w z + ((n : ℝ) + 1)⁻¹ • v z)) μ)
    (h0 : AEStronglyMeasurable (fun z => f z (w z)) μ) :
    AEStronglyMeasurable (fun z => fderiv ℝ (f z) (w z) (v z)) μ := by
  sorry

end Nemytskii
