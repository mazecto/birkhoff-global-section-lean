import Definitions.Def_BirkhoffGlobalSection_CanonicalPositiveFrame
import Definitions.Def_BirkhoffGlobalSection_RegularizationModel
open BirkhoffGlobalSection HryniewiczCriterion

theorem BirkhoffGlobalSection.radial_contact_transverse_angle_conjugacy
    (G : Phase → ℝ) (x : ℝ → Phase) (T : ℝ)
    (hx : IsPeriodicHamiltonianSolutionIn G {y | IsStrictlyConvexStarShapedAt G y} x T)
    (Y : ℝ → (Phase →L[ℝ] Phase))
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ Phase)
    (hY : ∀ t : ℝ, HasDerivAt Y
      ((fderiv ℝ (hamiltonianVectorField G) (x t)).comp (Y t)) t)
    (v : Phase) (hv : fderiv ℝ G (x 0) v = 0)
    (hvne : transverseFrameCoordinates (TangentialHessian.grad G (x 0)) v ≠ 0)
    (θ : ℝ → ℝ) (hθc : Continuous θ)
    (hθ : ∀ t : ℝ, ∃ ρ : ℝ, 0 < ρ ∧
      transverseFrameCoordinates (TangentialHessian.grad G (x t)) (Y t v) =
        ![ρ * Real.cos (θ t), ρ * Real.sin (θ t)]) :
    ∃ (s : ℝ) (β a : ℝ → ℝ),
      s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      IsAngleLift (canonicalTransversePath G x T Y) s β ∧
      StrictMono a ∧
      (∀ u : ℝ, a (u + 2 * Real.pi) = a u + 2 * Real.pi) ∧
      θ T - θ 0 = a (β 1) - a s := by sorry
