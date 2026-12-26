import Mathlib

namespace FiniteEnergyPlane

/-- Points near the graph of a continuous function on a compact set. Let `f` be continuous on a
compact set `K`. For every `ε > 0` there is `δ > 0` such that, whenever `a, a' ∈ K` satisfy
`dist a a' < δ` and `y` satisfies `dist y (f a') < δ`, then `dist y (f a) < ε`. -/
theorem exists_pos_dist_lt_of_dist_lt_of_isCompact {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ a' ∈ K, ∀ y : Y, dist a a' < δ → dist y (f a') < δ →
      dist y (f a) < ε := by
  sorry

end FiniteEnergyPlane
