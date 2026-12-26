import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.homogeneous_graph_angle_transport (K : R4 → ℝ) (hK : IsHomogeneousConvexModel K)
    (Q : PeriodicOrbit K) (Z : ℝ → (R4 →L[ℝ] R4)) (hZ : IsLinearizedFlow K Q.x Z) :
    ∃ θ α : ℝ → ℝ, IsDetAngleLift (fun t => graphUnitary4 (frameFlowMatrix K Q Z t)) Q.T θ ∧
      IsPolarAngleLift (linearizedXiPath K Q Z) α ∧ θ Q.T = 2 * α 1 := by sorry
