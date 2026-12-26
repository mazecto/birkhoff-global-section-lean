import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

open Metric Set Filter Topology
open scoped ContDiff

namespace Nemytskii

universe u

/-- If `Ψ : P × E → F` is `C^∞` on `K ×ˢ univ`, where `K ⊆ P` is compact with unique
differentiability and `E` is proper, and `p : X → P` is continuous with values in `K`, then the
partial maps `a ↦ Ψ (p x, a)` are `C^∞`, and each of their derivatives is jointly continuous in
`(x, a)` and bounded on `X × closedBall 0 R` for every `R`. -/
theorem iteratedFDeriv_bounds_of_contDiffOn_prod_univ {X : Type*} [TopologicalSpace X]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : P × E → F) (K : Set P) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (hΨ : ContDiffOn ℝ ∞ Ψ (K ×ˢ univ)) (p : X → P) (hp : Continuous p) (hpK : ∀ x, p x ∈ K) :
    (∀ x, ContDiff ℝ ∞ ((fun x a => Ψ (p x, a)) x)) ∧
      (∀ k : ℕ, Continuous (fun y : X × E => iteratedFDeriv ℝ k ((fun x a => Ψ (p x, a)) y.1) y.2)) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ x, ∀ a ∈ closedBall (0 : E) R,
        ‖iteratedFDeriv ℝ k ((fun x a => Ψ (p x, a)) x) a‖ ≤ C := by
  sorry

end Nemytskii
