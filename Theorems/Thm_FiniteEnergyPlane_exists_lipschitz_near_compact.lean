import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

namespace FiniteEnergyPlane

open Metric Set

/-- Uniform bounds near a compact set. Let `f` be a `C¹` map on an open subset `O` of a
finite-dimensional real normed space and `K ⊆ O` compact. There are `δ > 0` and `D ≥ 0` such
that for every `p ∈ K` the closed ball `closedBall p δ` lies in `O`, `‖f y‖ ≤ D` on it, and `f` is
`D`-Lipschitz on it. -/
theorem exists_lipschitz_near_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {O : Set E}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 f O) {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ δ > 0, ∃ D, 0 ≤ D ∧ ∀ p ∈ K, closedBall p δ ⊆ O ∧
      ∀ y ∈ closedBall p δ, ‖f y‖ ≤ D ∧ ∀ y' ∈ closedBall p δ, ‖f y - f y'‖ ≤ D * ‖y - y'‖ := by
  sorry

end FiniteEnergyPlane
