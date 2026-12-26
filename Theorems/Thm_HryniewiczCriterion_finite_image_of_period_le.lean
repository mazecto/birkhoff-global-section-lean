import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- If all periodic orbits of period at most `a` on a strictly star-shaped level are non-degenerate, then their
images form a finite set. -/
theorem finite_image_of_period_le (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) {a : ℝ}
    (ha : ∀ R : PeriodicOrbit H, R.T ≤ a → ¬ (∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H R.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H R Y 1).mulVec v = v)) :
    {I : Set R4 | ∃ R : PeriodicOrbit H, R.T ≤ a ∧ R.image = I}.Finite := by sorry

end HryniewiczCriterion
