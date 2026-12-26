import Definitions.Def_BirkhoffGlobalSection_CanonicalPositiveFrame
import Definitions.Def_BirkhoffGlobalSection_RegularizationModel
open BirkhoffGlobalSection HryniewiczCriterion

theorem BirkhoffGlobalSection.canonical_model_frame_data (G : Phase → ℝ) (x : ℝ → Phase) (T : ℝ)
    (hx : IsPeriodicHamiltonianSolutionIn G {y | IsStrictlyConvexStarShapedAt G y} x T)
    (Y : ℝ → (Phase →L[ℝ] Phase))
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ Phase)
    (hY : ∀ t : ℝ, HasDerivAt Y
      ((fderiv ℝ (BirkhoffGlobalSection.hamiltonianVectorField G) (x t)).comp (Y t)) t) :
    (∀ t, (canonicalRadialFrame G x t).transpose * omegaMat *
      canonicalRadialFrame G x t = omegaMat) ∧
    (∀ t, 0 < (Complex.I * cdet (canonicalRadialFrame G x t)).re) ∧
    (∀ i j, Continuous fun t => canonicalRadialFrame G x t i j) ∧
    (canonicalRadialFrame G x T = canonicalRadialFrame G x 0) ∧
    (∀ i j, ContinuousOn (fun τ => canonicalTransversePath G x T Y τ i j) (Set.Icc 0 1)) ∧
    canonicalTransversePath G x T Y 0 = 1 := by sorry
