import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Continuous differentiability from a locally uniform quadratic remainder.** Let `T : X → Z`
be a map between real normed spaces, `U ⊆ X` open, and `D : X → (X →L[ℝ] Z)`. Suppose every
`x₀ ∈ U` has a ball `B(x₀, δ)` and a constant `M` such that
`‖T (x + v) - T x - D x v‖ ≤ M ‖v‖²` whenever `x` and `x + v` lie in `B(x₀, δ)`.
Then `T` is `C¹` on `U`. -/
theorem contDiffOn_one_of_norm_sub_sub_le_sq {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set X} (hU : IsOpen U)
    (T : X → Z) (D : X → X →L[ℝ] Z)
    (h : ∀ x₀ ∈ U, ∃ δ > 0, ∃ M : ℝ, ∀ x ∈ ball x₀ δ, ∀ v : X, x + v ∈ ball x₀ δ →
      ‖T (x + v) - T x - D x v‖ ≤ M * ‖v‖ ^ 2) :
    ContDiffOn ℝ 1 T U := by
  sorry

end Nemytskii
