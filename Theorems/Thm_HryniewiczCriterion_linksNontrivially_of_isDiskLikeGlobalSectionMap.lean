import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.linksNontrivially_of_isDiskLikeGlobalSectionMap (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) (P Q : PeriodicOrbit H)
    (e : Plane → R4) (he : IsDiskLikeGlobalSectionMap H P e) (hQ : Q.image ≠ P.image) :
    LinksNontrivially P Q := by sorry
