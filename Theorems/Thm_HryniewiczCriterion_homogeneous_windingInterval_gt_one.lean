import Theorems.Thm_HryniewiczCriterion_homogeneous_frame_flow_split
import Theorems.Thm_HryniewiczCriterion_positive_path_graph_angle_bound
import Theorems.Thm_HryniewiczCriterion_homogeneous_graph_angle_transport
import Theorems.Thm_HryniewiczCriterion_polar_angle_windingInterval_gt_one
import Definitions.Def_HryniewiczCriterion_GraphAngle

section


open HryniewiczCriterion
open scoped ContDiff

private theorem solution (K : R4 → ℝ) (hK : IsHomogeneousConvexModel K)
    (Q : PeriodicOrbit K) (Z : ℝ → (R4 →L[ℝ] R4)) (hZ : IsLinearizedFlow K Q.x Z) :
    ∀ d ∈ windingInterval (linearizedXiPath K Q Z), 1 < d := by
  obtain ⟨⟨hs, hdet, h0⟩, hY0, ⟨S, hSc, hSpos, hd⟩, hend⟩ :=
    homogeneous_frame_flow_split K hK Q Z hZ
  obtain ⟨θ, α, hθ, hα, hθα⟩ := homogeneous_graph_angle_transport K hK Q Z hZ
  have hC := positive_path_graph_angle_bound (frameFlowMatrix K Q Z) S Q.T Q.T_pos hSc hSpos
    hY0 hd _ hend θ hθ
  exact polar_angle_windingInterval_gt_one _ hs hdet h0 α hα (by linarith)

end

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.homogeneous_windingInterval_gt_one (K : R4 → ℝ) (hK : IsHomogeneousConvexModel K)
    (Q : PeriodicOrbit K) (Z : ℝ → (R4 →L[ℝ] R4)) (hZ : IsLinearizedFlow K Q.x Z) :
    ∀ d ∈ windingInterval (linearizedXiPath K Q Z), 1 < d := by
  first
  | exact _root_.solution K hK Q Z hZ
  | (apply _root_.solution <;> assumption)
