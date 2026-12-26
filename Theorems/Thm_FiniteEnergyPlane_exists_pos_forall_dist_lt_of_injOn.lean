import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact

namespace FiniteEnergyPlane

/-- A continuous injective map on a compact set is uniformly invertible near each of its points: for
`x ∈ K` and `ε > 0` there is `η > 0` such that every `w ∈ K` with `dist (f w) (f x) < η` satisfies
`dist w x < ε`. -/
theorem exists_pos_forall_dist_lt_of_injOn {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y)
    (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K) (x : X)
    (hx : x ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ w ∈ K, dist (f w) (f x) < η → dist w x < ε := by
  sorry

end FiniteEnergyPlane
