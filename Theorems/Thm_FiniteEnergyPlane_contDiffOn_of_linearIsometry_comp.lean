import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace FiniteEnergyPlane

open scoped ContDiff

universe u

/-- Smoothness through a linear isometry: if `ι : S →ₗᵢ[ℝ] E` is a linear isometry from a complete
space and `ι ∘ G` is `C^∞` on an open set `U`, then `G` is `C^∞` on `U`. In particular a map into a
closed subspace is smooth as soon as it is smooth into the ambient space. -/
theorem contDiffOn_of_linearIsometry_comp {X S E : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) {G : X → S} {U : Set X}
    (hU : IsOpen U) (h : ContDiffOn ℝ ∞ (ι ∘ G) U) : ContDiffOn ℝ ∞ G U := by
  sorry

end FiniteEnergyPlane
