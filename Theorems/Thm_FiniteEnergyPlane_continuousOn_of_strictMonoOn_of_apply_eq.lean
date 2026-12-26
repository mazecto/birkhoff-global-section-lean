import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A function `G` solving `F x (G x) = y x`, where each `F x` is strictly increasing on an open set
`I` containing the values of `G`, each `F · s` is continuous and `y` is continuous, is continuous. -/
theorem continuousOn_of_strictMonoOn_of_apply_eq {X : Type*} [TopologicalSpace X] {S : Set X}
    {I : Set ℝ} (hI : IsOpen I) (F : X → ℝ → ℝ)
    (hF : ∀ s ∈ I, ContinuousOn (fun x => F x s) S) (hmono : ∀ x ∈ S, StrictMonoOn (F x) I)
    (G y : X → ℝ) (hG : ∀ x ∈ S, G x ∈ I) (hy : ContinuousOn y S)
    (hFG : ∀ x ∈ S, F x (G x) = y x) : ContinuousOn G S := by
  sorry

end FiniteEnergyPlane
