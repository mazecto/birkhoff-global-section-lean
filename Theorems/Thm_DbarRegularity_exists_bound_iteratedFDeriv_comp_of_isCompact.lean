import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

namespace DbarRegularity

open Metric Set

/-- Uniform derivative bounds for `w ↦ G (w.1, j w, w.2)` over all inner maps `j` with values in a
compact set and bounded derivatives. Let `G : Λ × T × E → F` be `Cⁿ` near every point `(p₀, t, e₀)`
with `t ∈ K`, `K ⊆ T` compact, and `C ∈ ℝ`. Then there are `δ > 0` and `M` such that for every map
`j : Λ × E → T` and every `x` within `δ` of `(p₀, e₀)` at which `j` is `Cⁿ`, `j x ∈ K` and the
derivatives of `j` of orders `1, …, n` are bounded by `C`, the derivatives of order `≤ n` of
`w ↦ G (w.1, j w, w.2)` at `x` are bounded by `M`. -/
theorem exists_bound_iteratedFDeriv_comp_of_isCompact {Λ T E F : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Λ × T × E → F) (n : ℕ)
    (K : Set T) (hK : IsCompact K) (p₀ : Λ) (e₀ : E)
    (hG : ∀ t ∈ K, ContDiffAt ℝ n G (p₀, t, e₀)) (C : ℝ) :
    ∃ δ > 0, ∃ M : ℝ, ∀ j : Λ × E → T, ∀ x ∈ ball (p₀, e₀) δ, ContDiffAt ℝ n j x → j x ∈ K →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i j x‖ ≤ C) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun w : Λ × E => G (w.1, j w, w.2)) x‖ ≤ M := by
  sorry

end DbarRegularity
