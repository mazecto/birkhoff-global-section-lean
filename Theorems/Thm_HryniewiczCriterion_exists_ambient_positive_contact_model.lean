import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.exists_ambient_positive_contact_model
    (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) (hC : IsStrictlyConvexLevel H) :
    ∃ G : R4 → ℝ, IsStrictlyStarShapedLevel G ∧ energySurface G = energySurface H ∧
      (∀ x : R4, G x = 1 → ∀ v : R4, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ G) x v v) ∧
      ∀ (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)),
        IsLinearizedFlow H P.x Y →
        ∃ (Q : PeriodicOrbit G) (Z : ℝ → (R4 →L[ℝ] R4)),
          IsLinearizedFlow G Q.x Z ∧
          linearizedXiPath G Q Z = linearizedXiPath H P Y := by sorry
