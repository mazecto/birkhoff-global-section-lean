import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

namespace DbarRegularity

/-- Uniform bounds for the derivatives of a `Cⁿ` map on a compact set. If `f` is `Cⁿ` on a set `s` of
unique differentiability and `K ⊆ s` is compact, then the within-derivatives of `f` along `s` of order
`≤ n` are bounded on `K` by a single constant. -/
theorem exists_bound_iteratedFDerivWithin_of_isCompact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set E) (hs : UniqueDiffOn ℝ s)
    (n : ℕ) (f : E → F) (hf : ContDiffOn ℝ n f s) (K : Set E) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ M : ℝ, ∀ x ∈ K, ∀ m ≤ n, ‖iteratedFDerivWithin ℝ m f s x‖ ≤ M := by
  sorry

end DbarRegularity
