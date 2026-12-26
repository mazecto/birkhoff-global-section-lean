import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Non-degeneracy of all periodic orbits of period at most `a` is an open condition: it is kept, together with
strict star-shapedness, by all perturbations supported in a fixed ball that are small in some `C^N` norm. -/
theorem exists_nhds_nondegenerate_of_period_le (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) (r : ℝ) {a : ℝ}
    (ha : ∀ R : PeriodicOrbit H, R.T ≤ a → ¬ (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ h : R4 → ℝ, ContDiff ℝ ∞ h → (∀ y, r ≤ ‖y‖ → h y = 0) →
      (∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m h y‖ ≤ δ) →
      IsStrictlyStarShapedLevel (fun y => H y + h y) ∧
        ∀ R : PeriodicOrbit (fun y => H y + h y), R.T ≤ a → ¬ (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow (fun y => H y + h y) R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath (fun y => H y + h y) R Y 1).mulVec v = v) := by sorry

end HryniewiczCriterion
