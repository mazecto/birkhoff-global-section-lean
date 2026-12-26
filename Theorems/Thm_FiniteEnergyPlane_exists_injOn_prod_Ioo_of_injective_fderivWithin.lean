import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Set Topology

/-- Stability of an embedding in a one-parameter family. Let `K` be a compact convex set of unique
differentiability in a finite-dimensional real normed space and `Φ` a `C¹` map on `(-ε₀, ε₀) × K` whose
slice `x ↦ Φ (0, x)` is injective on `K` and whose derivative (within `(-ε₀, ε₀) × K`) is injective at every
point of `{0} × K`. Then for some `ε ∈ (0, ε₀]` the map `Φ` is injective on `(-ε, ε) × K` with injective
derivative (within `(-ε, ε) × K`) at every point. -/
theorem exists_injOn_prod_Ioo_of_injective_fderivWithin {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set X) (hK : IsCompact K) (hKc : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (Φ : ℝ × X → E) (hΦ : ContDiffOn ℝ 1 Φ (Ioo (-ε₀) ε₀ ×ˢ K))
    (hinj : InjOn (fun x => Φ (0, x)) K)
    (hd : ∀ x ∈ K, Function.Injective (fderivWithin ℝ Φ (Ioo (-ε₀) ε₀ ×ˢ K) (0, x))) :
    ∃ ε > 0, ε ≤ ε₀ ∧ InjOn Φ (Ioo (-ε) ε ×ˢ K) ∧
      ∀ p ∈ Ioo (-ε) ε ×ˢ K, Function.Injective (fderivWithin ℝ Φ (Ioo (-ε) ε ×ˢ K) p) := by
  sorry

end FiniteEnergyPlane
