import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open HryniewiczCriterion
open scoped ContDiff

/-- The path `linearizedXiPath H P Y` acts on `ξ`-coordinates as the linearized flow: for `w` tangent
to the level at `x(0)` and every `τ ∈ ℝ`, it maps the coordinates of the projection of `w` to `ξ` to
those of the projection of `Y(Tτ) w`. -/
theorem HryniewiczCriterion.linearizedXiPath_mulVec_xiCoords (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (w : R4) (hw : fderiv ℝ H (P.x 0) w = 0) (τ : ℝ) :
    (linearizedXiPath H P Y τ).mulVec (xiCoords H (P.x 0) (reebProjection H (P.x 0) w)) =
      xiCoords H (P.x (P.T * τ)) (reebProjection H (P.x (P.T * τ)) (Y (P.T * τ) w)) := by sorry
