import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace HryniewiczCriterion

/-- Hryniewicz, Theorem 1.7, "only if" direction: a prime periodic orbit of a
dynamically convex flow that bounds a disk-like global surface of section is unknotted
and has self-linking number `-1`. -/
theorem unknotted_selfLinking_of_bounds_global_section (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (hdc : IsDynamicallyConvex H)
    (P : PeriodicOrbit H) (hP : P.IsPrime)
    (hD : BoundsDiskLikeGlobalSection H P) :
    IsUnknotted H P ∧ HasSelfLinkingNumber H P (-1) := by sorry

end HryniewiczCriterion
