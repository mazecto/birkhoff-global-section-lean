import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A map that is continuous and injective on a compact set `K` has a continuous inverse on its
image at every point: if `f x` is close to `f x₀` (with `x, x₀ ∈ K`), then `x` is close to `x₀`. -/
theorem exists_pos_forall_dist_lt_of_injOn_of_isCompact {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hinj : Set.InjOn f K) (x₀ : X) (hx₀ : x₀ ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, dist (f x) (f x₀) < δ → dist x x₀ < ε := by
  sorry

end FiniteEnergyPlane
