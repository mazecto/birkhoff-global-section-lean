import Mathlib

open Metric Set Filter Topology BoundedContinuousFunction
open scoped ContDiff

namespace Nemytskii

universe u v

/-- **Smoothness of superposition operators on bounded continuous functions.** Let
`Φ : X → E → F` be such that each `Φ x` is `C^∞` and, for every `k`, the `k`-th derivative
`(x, a) ↦ D^k (Φ x) a` is jointly continuous and bounded on `X × closedBall 0 R` for every `R`.
Then `u ↦ (x ↦ Φ x (u x))` is a `C^∞` map `(X →ᵇ E) → (X →ᵇ F)`. -/
theorem exists_contDiff_superposition {X : Type u} [TopologicalSpace X]
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : X → E → F)
    (hs : ∀ x, ContDiff ℝ ∞ (Φ x))
    (hc : ∀ k : ℕ, Continuous (fun p : X × E => iteratedFDeriv ℝ k (Φ p.1) p.2))
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ x, ∀ a ∈ closedBall (0 : E) R,
      ‖iteratedFDeriv ℝ k (Φ x) a‖ ≤ C) :
    ∃ N : (X →ᵇ E) → (X →ᵇ F), ContDiff ℝ ∞ N ∧ ∀ u x, N u x = Φ x (u x) := by
  sorry

end Nemytskii
