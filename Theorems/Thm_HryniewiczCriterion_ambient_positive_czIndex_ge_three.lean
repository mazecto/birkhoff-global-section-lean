import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.ambient_positive_czIndex_ge_three
    (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (hpos : ∀ x : R4, H x = 1 → ∀ v : R4, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ H) x v v)
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4))
    (hY : IsLinearizedFlow H P.x Y) :
    3 ≤ czIndexOfPath (linearizedXiPath H P Y) := by sorry
