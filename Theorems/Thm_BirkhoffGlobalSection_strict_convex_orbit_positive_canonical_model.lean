import Definitions.Def_BirkhoffGlobalSection_CanonicalPositiveFrame
import Definitions.Def_BirkhoffGlobalSection_RegularizationModel
open BirkhoffGlobalSection HryniewiczCriterion

theorem BirkhoffGlobalSection.strict_convex_orbit_positive_canonical_model
    (G : Phase → ℝ) (x : ℝ → Phase) (T : ℝ)
    (hx : IsPeriodicHamiltonianSolutionIn G {y | IsStrictlyConvexStarShapedAt G y} x T)
    (Y : ℝ → (Phase →L[ℝ] Phase))
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ Phase)
    (hY : ∀ t : ℝ, HasDerivAt Y
      ((fderiv ℝ (hamiltonianVectorField G) (x t)).comp (Y t)) t) :
    IsPositiveMovingFrame (canonicalRadialFrame G x) (canonicalTransversePath G x T Y) T := by sorry
