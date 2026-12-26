import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

namespace DbarRegularity

open Metric Set

/-- Linear growth of the derivatives of a map that is affine along a direction. Let `f` be `Cⁿ` on an
open set `S` that is invariant under translation by the range of `ι : Y →L[ℝ] E`, and let `f` be
affine along `ι` at every point of `S`. If the derivatives of order `≤ n` of `f` are bounded by `M` at
the points `x + ι v` with `x ∈ S₀ ⊆ S` and `‖v‖ < δ`, then at `x + ι v` for every `v` they are bounded
by `(3 M + 4 M / δ) (1 + ‖v‖)`. -/
theorem norm_iteratedFDeriv_le_of_add_affine {E Y G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (S : Set E) (hS : IsOpen S) (n : ℕ) (f : E → G) (hf : ContDiffOn ℝ n f S)
    (ι : Y →L[ℝ] E) (hSι : ∀ x ∈ S, ∀ v : Y, x + ι v ∈ S)
    (haff : ∀ x ∈ S, ∀ v v' : Y, f (x + ι (v + v')) = f (x + ι v) + f (x + ι v') - f x)
    (S₀ : Set E) (hS₀ : S₀ ⊆ S) (δ M : ℝ) (hδ : 0 < δ)
    (hM : ∀ x ∈ S₀, ∀ v : Y, ‖v‖ < δ → ∀ m ≤ n, ‖iteratedFDeriv ℝ m f (x + ι v)‖ ≤ M) :
    ∀ x ∈ S₀, ∀ v : Y, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m f (x + ι v)‖ ≤ (3 * M + 4 * M / δ) * (1 + ‖v‖) := by
  sorry

end DbarRegularity
