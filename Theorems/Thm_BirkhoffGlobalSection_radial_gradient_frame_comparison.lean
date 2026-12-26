import Mathlib
import Definitions.Def_BirkhoffGlobalSection_CanonicalPositiveFrame
open BirkhoffGlobalSection HryniewiczCriterion
open scoped ContDiff

theorem BirkhoffGlobalSection.radial_gradient_frame_comparison (G : Phase → ℝ) (x : ℝ → Phase) (T : ℝ)
    (hxc : Continuous x) (hG : ∀ t, ContDiffAt ℝ 2 G (x t))
    (hr : ∀ t, 0 < fderiv ℝ G (x t) (x t)) (hperiod : x T = x 0)
    (hFsp : ∀ t, (canonicalRadialFrame G x t).transpose * omegaMat *
      canonicalRadialFrame G x t = omegaMat)
    (hFc : ∀ i j, Continuous fun t => canonicalRadialFrame G x t i j) :
    ∃ A : ℝ → (ℂ →L[ℝ] ℂ), Continuous A ∧ A T = A 0 ∧
      (∀ t z, z ≠ 0 → 0 < (star z * A t z).im) ∧
      (∀ t w, fderiv ℝ G (x t) w = 0 →
        (⟨transverseFrameCoordinates (TangentialHessian.grad G (x t)) w 0,
           transverseFrameCoordinates (TangentialHessian.grad G (x t)) w 1⟩ : ℂ) =
        A t ⟨((canonicalRadialFrame G x t)⁻¹.mulVec (toHryn w)) 2,
             ((canonicalRadialFrame G x t)⁻¹.mulVec (toHryn w)) 3⟩) := by sorry
