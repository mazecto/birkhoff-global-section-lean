import Mathlib

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `f : P × ℝ → ℝ` be smooth, `P` a finite-dimensional real normed space, such that every
`f (p, ·)` has positive derivative and bounded distance from the identity. Then the fibrewise
inverse of `f` exists and is smooth in both variables. -/
theorem exists_contDiff_fiberwise_inverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {f : P × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p u, 0 < deriv (fun u => f (p, u)) u) (hC : ∀ p, ∃ C, ∀ u, |f (p, u) - u| ≤ C) :
    ∃ g : P × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ p w, f (p, g (p, w)) = w) ∧ ∀ p u, g (p, f (p, u)) = u := by
  sorry

end FiniteEnergyPlane
