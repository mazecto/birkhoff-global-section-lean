import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Suppose that every degenerate periodic orbit of `H` of period at most `A` is prime and avoids the compact set
`K`. In every `C^N` neighbourhood of `H` there is `H + h`, with `h` vanishing near `K` and off the ball of
radius `r`, whose level is strictly star-shaped and has no degenerate periodic orbit of period at most `A`. -/
theorem exists_perturbation_nondegenerate_of_isPrime (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) {r : ℝ}
    (hr : ∀ y, H y = 1 → ‖y‖ < r) {K : Set R4} (hK : IsCompact K) {A : ℝ}
    (hA : ∀ R : PeriodicOrbit H, R.T ≤ A → (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v) → R.IsPrime ∧ ∀ t, R.x t ∉ K)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ h : R4 → ℝ, ContDiff ℝ ∞ h ∧ (∀ y, r ≤ ‖y‖ → h y = 0) ∧
      (∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, h y = 0) ∧
      (∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m h y‖ ≤ δ) ∧
      IsStrictlyStarShapedLevel (fun y => H y + h y) ∧
      ∀ R : PeriodicOrbit (fun y => H y + h y), R.T ≤ A → ¬ (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow (fun y => H y + h y) R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath (fun y => H y + h y) R Y 1).mulVec v = v) := by sorry

end HryniewiczCriterion
