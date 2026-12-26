import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.exists_homogeneous_convex_model (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (hpos : ∀ x : R4, H x = 1 → ∀ v : R4, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ H) x v v) :
    ∃ K : R4 → ℝ, IsHomogeneousConvexModel K ∧ energySurface K = energySurface H ∧
      ∀ (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)), IsLinearizedFlow H P.x Y →
        ∃ (Q : PeriodicOrbit K) (Z : ℝ → (R4 →L[ℝ] R4)), IsLinearizedFlow K Q.x Z ∧
          windingInterval (linearizedXiPath K Q Z) = windingInterval (linearizedXiPath H P Y) := by sorry
