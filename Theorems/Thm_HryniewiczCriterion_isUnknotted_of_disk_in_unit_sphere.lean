import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace HryniewiczCriterion

/-- Let `P` be a periodic orbit on a strictly star-shaped level. If the radial projection of `P` to the
unit sphere is the boundary of a smoothly embedded closed disk in the sphere, then `P` is unknotted. -/
theorem isUnknotted_of_disk_in_unit_sphere (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (e : Plane → R4) (he : IsSmoothDiskEmbedding e)
    (hs : ∀ u, euclidNorm (e u) = 1) (hb : e '' unitCircle = radialNormalize '' P.image) :
    IsUnknotted H P := by sorry

end HryniewiczCriterion
