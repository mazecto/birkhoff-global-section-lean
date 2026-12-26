import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Let `K` be a compact union of periodic orbits of `H` such that all periodic orbits in `K` are non-degenerate,
and suppose that all periodic orbits of period at most `a` are non-degenerate. In every `C^N` neighbourhood of
`H` there is `H + h`, with `h` vanishing near `K` and off the ball of radius `r`, whose level is strictly
star-shaped and whose degenerate periodic orbits of period at most `2a` are prime and avoid `K`. -/
theorem exists_perturbation_multiple_covers_nondegenerate (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) {r : ℝ}
    (hr : ∀ y, H y = 1 → ‖y‖ < r) {K : Set R4} (hK : IsCompact K)
    (hKcov : ∀ y ∈ K, ∃ P : PeriodicOrbit H, P.image ⊆ K ∧ y ∈ P.image)
    (hKnd : ∀ R : PeriodicOrbit H, R.image ⊆ K → ¬ (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v)) {a : ℝ}
    (ha : ∀ R : PeriodicOrbit H, R.T ≤ a → ¬ (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v))
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ h : R4 → ℝ, ContDiff ℝ ∞ h ∧ (∀ y, r ≤ ‖y‖ → h y = 0) ∧
      (∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, h y = 0) ∧
      (∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m h y‖ ≤ δ) ∧
      IsStrictlyStarShapedLevel (fun y => H y + h y) ∧
      ∀ R : PeriodicOrbit (fun y => H y + h y), R.T ≤ 2 * a → (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow (fun y => H y + h y) R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath (fun y => H y + h y) R Y 1).mulVec v = v) →
        R.IsPrime ∧ ∀ t, R.x t ∉ K := by sorry

end HryniewiczCriterion
