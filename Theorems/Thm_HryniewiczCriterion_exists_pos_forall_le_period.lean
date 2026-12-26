import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- The periods of the periodic orbits on a strictly star-shaped level are bounded below by a positive number. -/
theorem exists_pos_forall_le_period (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) :
    ∃ a > 0, ∀ R : PeriodicOrbit H, a ≤ R.T := by sorry

end HryniewiczCriterion
