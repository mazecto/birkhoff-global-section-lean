import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Suppose that every degenerate periodic orbit of `H` of period at most `A` is prime and avoids the compact set
`K`. There are finitely many smooth functions `g i`, supported in the ball of radius `r` and vanishing near
`K`, such that for every periodic orbit of period at most `A` and every degenerate direction `v` at it,
`Y(T) v = v + β X_H`, some `∫₀ᵀ d(g i)(x(t)) Y(t)v dt - β g i (x(0))` is not zero. -/
theorem exists_finite_separating_family (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) {r : ℝ}
    (hr : ∀ y, H y = 1 → ‖y‖ < r) {K : Set R4} (hK : IsCompact K) {A : ℝ}
    (hA : ∀ R : PeriodicOrbit H, R.T ≤ A → (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v) → R.IsPrime ∧ ∀ t, R.x t ∉ K) :
    ∃ (n : ℕ) (g : Fin n → R4 → ℝ), (∀ i, ContDiff ℝ ∞ (g i) ∧ (∀ y, r ≤ ‖y‖ → g i y = 0) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, g i y = 0) ∧
      ∀ (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)), P.T ≤ A → IsLinearizedFlow H P.x Y →
      ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      Y P.T v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (Y t v)) - β * g i (P.x 0) ≠ 0 := by sorry

end HryniewiczCriterion
