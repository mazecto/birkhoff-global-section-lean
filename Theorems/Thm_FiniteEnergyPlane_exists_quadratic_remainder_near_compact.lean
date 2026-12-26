import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

namespace FiniteEnergyPlane

open Metric Set

/-- Uniform first-order Taylor bounds near a compact set. Let `f` be a `C²` map on an open subset
`O` of a finite-dimensional real normed space and `K ⊆ O` compact. There are `δ > 0` and `D ≥ 0`
such that for every `p ∈ K` the closed ball `closedBall p δ` lies in `O`, `f` is `D`-Lipschitz on
it, and `‖f y - f p - Df(p)(y - p)‖ ≤ D ‖y - p‖²` for `y` in it. -/
theorem exists_quadratic_remainder_near_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {O : Set E} (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O)
    {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ δ > 0, ∃ D, 0 ≤ D ∧ ∀ p ∈ K, closedBall p δ ⊆ O ∧
      (∀ y ∈ closedBall p δ, ∀ y' ∈ closedBall p δ, ‖f y - f y'‖ ≤ D * ‖y - y'‖) ∧
      ∀ y ∈ closedBall p δ, ‖f y - f p - fderiv ℝ f p (y - p)‖ ≤ D * ‖y - p‖ ^ 2 := by
  sorry

end FiniteEnergyPlane
