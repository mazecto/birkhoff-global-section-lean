import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- A periodic orbit is degenerate on `ξ` if and only if some vector tangent to the level at the starting point,
not a multiple of `X_H`, is fixed by the linearized flow over the period up to a multiple of `X_H`. -/
theorem exists_mulVec_eq_iff (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y) :
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (linearizedXiPath H P Y 1).mulVec v = v) ↔
      ∃ (w : R4) (c : ℝ), fderiv ℝ H (P.x 0) w = 0 ∧
        Y P.T w = w + c • hamiltonianVectorField H (P.x 0) ∧
        ∀ e : ℝ, w ≠ e • hamiltonianVectorField H (P.x 0) := by sorry

end HryniewiczCriterion
