import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Set Topology

/-- Embeddings are stable under `C¹`-small perturbations on a compact convex set. Let `s` be a
compact convex set of unique differentiability in a finite-dimensional real normed space and `u₀` a
`C¹` map on `s` that is injective on `s` with injective derivative (within `s`) at every point of `s`.
Then there is `δ > 0` such that every map `u` differentiable on `s` with
`‖u z - u₀ z‖ ≤ δ` and `‖Du(z) - Du₀(z)‖ ≤ δ` on `s` is injective on `s` with injective derivative
at every point of `s`. -/
theorem exists_injOn_of_norm_fderivWithin_sub_le {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set F) (hs : IsCompact s) (hsc : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (u₀ : F → E)
    (hu₀ : ContDiffOn ℝ 1 u₀ s) (hinj : InjOn u₀ s)
    (hd : ∀ z ∈ s, Function.Injective (fderivWithin ℝ u₀ s z)) :
    ∃ δ > 0, ∀ u : F → E, DifferentiableOn ℝ u s →
      (∀ z ∈ s, ‖u z - u₀ z‖ ≤ δ ∧ ‖fderivWithin ℝ u s z - fderivWithin ℝ u₀ s z‖ ≤ δ) →
      InjOn u s ∧ ∀ z ∈ s, Function.Injective (fderivWithin ℝ u s z) := by
  sorry

end FiniteEnergyPlane
