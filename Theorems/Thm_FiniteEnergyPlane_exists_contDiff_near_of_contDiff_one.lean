import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Smooth approximation in `C¹` with control of the support. Let `f` be a compactly supported `C¹` function on a finite-dimensional
real normed space, `U` an open set containing the support of `f`, and `ε > 0`. There is a smooth compactly supported `g` with support in
`U` such that `|g - f| ≤ ε` and `|Dg - Df| ≤ ε` everywhere. -/
theorem exists_contDiff_near_of_contDiff_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (U : Set E) (hU : IsOpen U) (hfU : tsupport f ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      ∀ x, |g x - f x| ≤ ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
