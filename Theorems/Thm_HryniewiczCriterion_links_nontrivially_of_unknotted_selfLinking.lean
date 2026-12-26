import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace HryniewiczCriterion

/-- Hryniewicz, Lemma 3.12: if `P̄` is a prime, unknotted periodic orbit with
`sl(P̄) = -1` of a dynamically convex flow, every periodic orbit geometrically different
from `P̄` links non-trivially with `P̄`. -/
theorem links_nontrivially_of_unknotted_selfLinking (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (hdc : IsDynamicallyConvex H)
    (P : PeriodicOrbit H) (hP : P.IsPrime)
    (hu : IsUnknotted H P) (hsl : HasSelfLinkingNumber H P (-1))
    (Q : PeriodicOrbit H) (hQ : Q.image ≠ P.image) :
    LinksNontrivially P Q := by sorry

end HryniewiczCriterion
