import Mathlib

open Set Filter Topology
open scoped ContDiff

namespace SmoothLoop

/-- Smooth families of loops as functions on the circle. Let `f : G × ℝ → F` be smooth and `1`-periodic
in the second variable. Then there is a smooth map `k : G × ℝ² → F` with
`k (τ, (cos 2πt, sin 2πt)) = f (τ, t)`. -/
theorem exists_contDiff_circle_family {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G × ℝ → F) (hf : ContDiff ℝ ∞ f) (hper : ∀ τ t, f (τ, t + 1) = f (τ, t)) :
    ∃ k : G × (Fin 2 → ℝ) → F, ContDiff ℝ ∞ k ∧
      ∀ τ t, k (τ, ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) = f (τ, t) := by sorry

end SmoothLoop
