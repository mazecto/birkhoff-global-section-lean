import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Joint smoothness from partial information, up to the boundary of a convex set. Let `I ⊆ ℝ` be
open, `S ⊆ V` convex with nonempty interior, and `G k : ℝ × V → X`, `k ∈ ℕ`, with `X` complete. If the
slices of every `G k` are smooth on `S`, all their derivatives within `S` are jointly continuous on
`I × S`, and `∂(G k)/∂τ = G (k+1)` on `I × S`, then `G 0` is `Cⁿ` on `I × S` for every `n`. -/
theorem contDiffOn_prod_of_deriv_slices.{v, w} {V : Type v} {X : Type (max v w)}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (G : ℕ → ℝ × V → X)
    (h1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ ∞ (fun x => G k (τ, x)) S)
    (h2 : ∀ k a : ℕ, ContinuousOn
      (fun p : ℝ × V => iteratedFDerivWithin ℝ a (fun x => G k (p.1, x)) S p.2) (I ×ˢ S))
    (h3 : ∀ k, ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => G k (τ, p.2)) (G (k + 1) p) p.1) (n : ℕ) :
    ContDiffOn ℝ n (G 0) (I ×ˢ S) := by
  sorry

end FiniteEnergyPlane
