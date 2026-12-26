import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Smoothness of a section from smoothness of its image under a fibrewise chart. Let `S` be the
product of the closed unit disk `D ⊆ ℂ` and the ball `B(0, r) ⊆ E`, and let `Φ : ℂ × E → F` be smooth
on `S` (derivatives within `S`). Let `ξ : ℂ → E` be `C¹` on `D` with values in `B(0, r)`, such that the
partial derivative of `Φ` in the `E`-direction at `(z, ξ z)` (taken within `S`) is bijective for every
`z ∈ D`. If `z ↦ Φ (z, ξ z)` is smooth on `D`, then `ξ` is smooth on `D`. -/
theorem contDiffOn_closedBall_of_contDiffOn_comp_graph {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (r : ℝ) (Φ : ℂ × E → F)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r)) (ξ : ℂ → E)
    (hξ : ContDiffOn ℝ 1 ξ (closedBall 0 1)) (hξr : Set.MapsTo ξ (closedBall 0 1) (ball 0 r))
    (hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Bijective
      ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r) (z, ξ z)).comp
        (ContinuousLinearMap.inr ℝ ℂ E)))
    (hu : ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1)) :
    ContDiffOn ℝ ∞ ξ (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
