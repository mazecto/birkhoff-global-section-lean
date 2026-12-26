import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Exchange of a parameter derivative and a space derivative up to the boundary of a convex set.
Let `I ⊆ ℝ` be open, `S ⊆ V` convex with nonempty interior, and `f, g : ℝ × V → X` with `X` complete. If
all slices of `f` and `g` are differentiable on `S`, `g` and its slice derivative are continuous on
`I × S`, and `∂f/∂τ = g` on `I × S`, then the slice derivative of `f` within `S` is differentiable in
`τ`, with derivative the slice derivative of `g`. -/
theorem hasDerivAt_fderivWithin_slice {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (f g : ℝ × V → X)
    (hf : ∀ τ ∈ I, DifferentiableOn ℝ (fun x => f (τ, x)) S)
    (hg : ∀ τ ∈ I, DifferentiableOn ℝ (fun x => g (τ, x)) S)
    (hgc : ContinuousOn g (I ×ˢ S))
    (hg' : ContinuousOn (fun p : ℝ × V => fderivWithin ℝ (fun x => g (p.1, x)) S p.2) (I ×ˢ S))
    (hfg : ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => f (τ, p.2)) (g p) p.1) :
    ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => fderivWithin ℝ (fun x => f (τ, x)) S p.2)
      (fderivWithin ℝ (fun x => g (p.1, x)) S p.2) p.1 := by
  sorry

end FiniteEnergyPlane
