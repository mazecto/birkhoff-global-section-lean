import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.linearizedFlow_solution_eq (H : R4 → ℝ) (U : Set R4) (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ H U) (x : ℝ → R4) (hxU : ∀ t, x t ∈ U)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H x Y) (w : ℝ → R4)
    (hw : ∀ t, HasDerivAt w (fderiv ℝ (hamiltonianVectorField H) (x t) (w t)) t) (t : ℝ) :
    w t = Y t (w 0) := by sorry
