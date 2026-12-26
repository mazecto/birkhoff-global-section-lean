import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.polar_angle_windingInterval_gt_one (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContDiffOn ℝ ∞ (fun t i j => φ t i j) (Set.Icc 0 1))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t).det = 1) (h0 : φ 0 = 1)
    (α : ℝ → ℝ) (hα : IsPolarAngleLift φ α)
    (h : 4 * Real.pi + eigenAngleSum (graphUnitary2 (φ 1)) ≤ 2 * α 1) :
    ∀ d ∈ windingInterval φ, 1 < d := by sorry
