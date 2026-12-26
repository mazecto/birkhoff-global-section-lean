import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Compact images near a boundary point of the unit disk. Let `S` be a strictly star-shaped level, `z' ∈ ∂D`
and `r > 0`, and put `W = (D ∩ B_r(z')) \ {z'}` with `D` the closed unit disk. Let `u k` be `C¹` and nonvanishing
on `W`, with the points of the unit circle in `W` mapped into `S`. Assume that on every compact subset of `W`
the gradient `|∇(u k)|` is bounded at the points of the open disk, uniformly in `k`. Then every compact subset
of `W` is mapped by all `u k` into one compact set not containing `0`. -/
theorem exists_isCompact_mapsTo_near_boundary_point_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (z' : ℂ) (hz' : ‖z'‖ = 1) (r : ℝ) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ 1 (u k) ((closedBall 0 1 ∩ ball z' r) \ {z'}))
    (hu₀ : ∀ k, ∀ z ∈ (closedBall 0 1 ∩ ball z' r) \ {z'}, u k z ≠ 0)
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z' r, z ≠ z' → u k z ∈ energySurface H)
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ (closedBall 0 1 ∩ ball z' r) \ {z'} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ (closedBall 0 1 ∩ ball z' r) \ {z'} →
      ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K' := by
  sorry

end FiniteEnergyPlane
