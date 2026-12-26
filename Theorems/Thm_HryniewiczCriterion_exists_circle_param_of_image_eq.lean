import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.exists_circle_param_of_image_eq (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (e : Plane → R4) (he : IsSmoothDiskEmbedding e) (hbd : e '' unitCircle = P.image) :
    ∃ u : ℝ → Plane, ContDiff ℝ ∞ u ∧ (∀ s, u (s + 1) = u s) ∧ (∀ s, u s ∈ unitCircle) ∧
      ∀ s, e (u s) = P.x (P.T * s) := by sorry
