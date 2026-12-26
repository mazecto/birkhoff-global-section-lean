import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

namespace FiniteEnergyPlane

open Metric

/-- A map that is continuous and injective on a compact set `K` has a uniform inverse modulus there:
for every `δ > 0` there is `η > 0` such that points of `K` whose images are `η`-close are `δ`-close. -/
theorem exists_pos_dist_lt_of_injOn_isCompact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) < η → dist x y < δ := by
  sorry

end FiniteEnergyPlane
