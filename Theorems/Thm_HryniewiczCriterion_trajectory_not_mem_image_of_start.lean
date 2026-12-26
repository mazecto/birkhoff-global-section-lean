import Definitions.Def_HryniewiczCriterion_Basic

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.trajectory_not_mem_image_of_start (H : R4 → ℝ) (hH : ContDiff ℝ ∞ H)
    (P : PeriodicOrbit H) (y : ℝ → R4) (hy : IsTrajectory H y) (hy0 : y 0 ∉ P.image) :
    ∀ t, y t ∉ P.image := by sorry
