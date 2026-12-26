import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace FiniteEnergyPlane

open scoped ContDiff

universe u

/-- Finite-order smoothness through a linear isometry: if `ι : S →ₗᵢ[ℝ] E` is a linear isometry
from a complete space and `ι ∘ G` is `C^n` (`n : ℕ`) on an open set `U`, then `G` is `C^n` on `U`.
In particular a map into a closed subspace is `C^n` as soon as it is `C^n` into the ambient
space. -/
theorem contDiffOn_nat_of_linearIsometry_comp (n : ℕ) {X S E : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) {G : X → S} {U : Set X}
    (hU : IsOpen U) (h : ContDiffOn ℝ n (ι ∘ G) U) : ContDiffOn ℝ n G U := by
  sorry

end FiniteEnergyPlane
