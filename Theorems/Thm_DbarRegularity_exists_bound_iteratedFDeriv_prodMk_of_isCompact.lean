import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

namespace DbarRegularity

open Metric Set

/-- Uniform bounds for the partial derivatives in the second variable near a compact slice. Let `f` be
`Cⁿ` on an open set `U ⊆ Z × E`, `K ⊆ Z` compact and `x₀ ∈ E` with `K × {x₀} ⊆ U`. Then for some
`δ > 0` and `M`, the derivatives of order `≤ n` of `y ↦ f (z, y)` are bounded by `M` on `ball x₀ δ`,
for every `z ∈ K`. -/
theorem exists_bound_iteratedFDeriv_prodMk_of_isCompact {Z E G : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (U : Set (Z × E)) (hU : IsOpen U) (n : ℕ) (f : Z × E → G)
    (hf : ContDiffOn ℝ n f U) (K : Set Z) (hK : IsCompact K) (x₀ : E)
    (hKU : ∀ z ∈ K, (z, x₀) ∈ U) :
    ∃ δ > 0, ∃ M : ℝ, ∀ z ∈ K, ∀ x ∈ ball x₀ δ, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (fun y => f (z, y)) x‖ ≤ M := by
  sorry

end DbarRegularity
