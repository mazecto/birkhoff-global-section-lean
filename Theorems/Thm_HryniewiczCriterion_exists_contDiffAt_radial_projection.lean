import Mathlib
import Definitions.Def_HryniewiczCriterion_Basic
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

/-- Smooth radial projection to a star-shaped level. -/
theorem exists_contDiffAt_radial_projection {H : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) :
    ∃ r : R4 → ℝ, (∀ y, y ≠ 0 → 0 < r y ∧ H (r y • y) = 1 ∧ ContDiffAt ℝ ∞ r y) ∧
      ∀ y, H y = 1 → r y = 1 := by
  sorry

end HryniewiczCriterion
