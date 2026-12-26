import Mathlib

section


open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal
open Metric Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

/-!
# SUP f36a28cd helper: measurability of directional derivatives
-/


namespace Nemytskii

private theorem aestronglyMeasurable_fderiv_apply_proof {α W F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → W → F) (w v : α → W) (hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ (f z) (w z))
    (hq : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (fun z => f z (w z + ((n : ℝ) + 1)⁻¹ • v z)) μ)
    (h0 : AEStronglyMeasurable (fun z => f z (w z)) μ) :
    AEStronglyMeasurable (fun z => fderiv ℝ (f z) (w z) (v z)) μ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hq
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun n z => (((n + N : ℕ) : ℝ) + 1) •
      (f z (w z + (((n + N : ℕ) : ℝ) + 1)⁻¹ • v z) - f z (w z)))
    (fun n => ((hN (n + N) (by omega)).sub h0).const_smul _) ?_
  filter_upwards [hd] with z hz
  refine hz.hasFDerivAt.lim (v z) (c := fun n : ℕ => (((n + N : ℕ) : ℝ) + 1)) ?_
  have : Tendsto (fun n : ℕ => (((n + N : ℕ) : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_add_const_right _ 1 ?_
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
  refine this.congr fun n => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end Nemytskii

open Nemytskii

private theorem solution {α W F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → W → F) (w v : α → W) (hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ (f z) (w z))
    (hq : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (fun z => f z (w z + ((n : ℝ) + 1)⁻¹ • v z)) μ)
    (h0 : AEStronglyMeasurable (fun z => f z (w z)) μ) :
    AEStronglyMeasurable (fun z => fderiv ℝ (f z) (w z) (v z)) μ :=
  by apply Nemytskii.aestronglyMeasurable_fderiv_apply_proof <;> assumption

end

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
  first
  | exact _root_.solution f w v hd hq h0
  | (apply _root_.solution <;> assumption)

end Nemytskii
