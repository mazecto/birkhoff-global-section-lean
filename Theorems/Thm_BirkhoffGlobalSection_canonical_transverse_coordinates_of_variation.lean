import Mathlib
import Definitions.Def_BirkhoffGlobalSection_CanonicalPositiveFrame
import Definitions.Def_BirkhoffGlobalSection_RegularizationModel
open BirkhoffGlobalSection HryniewiczCriterion

theorem BirkhoffGlobalSection.canonical_transverse_coordinates_of_variation
    (G : Phase → ℝ) (x : ℝ → Phase) (T : ℝ)
    (hx : IsPeriodicHamiltonianSolutionIn G {y | IsStrictlyConvexStarShapedAt G y} x T)
    (Y : ℝ → (Phase →L[ℝ] Phase))
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ Phase)
    (hY : ∀ t : ℝ, HasDerivAt Y
      ((fderiv ℝ (BirkhoffGlobalSection.hamiltonianVectorField G) (x t)).comp (Y t)) t)
    (v : Phase) (hv : fderiv ℝ G (x 0) v = 0)
    (hsp : ∀ t, (canonicalRadialFrame G x t).transpose * omegaMat *
      canonicalRadialFrame G x t = omegaMat) (τ : ℝ) :
    fderiv ℝ G (x (τ * T)) (Y (τ * T) v) = 0 ∧
    (fun i : Fin 2 => ((canonicalRadialFrame G x (τ * T))⁻¹.mulVec
      (toHryn (Y (τ * T) v))) i.succ.succ) =
    (canonicalTransversePath G x T Y τ).mulVec
      (fun i : Fin 2 => ((canonicalRadialFrame G x 0)⁻¹.mulVec (toHryn v)) i.succ.succ) := by sorry
