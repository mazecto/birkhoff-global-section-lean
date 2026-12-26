import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace HryniewiczCriterion

/-- Antipodally symmetric disk-like sections. Let `H` be an even function with strictly star-shaped,
dynamically convex level `{H = 1}`, and let `P` be a prime periodic orbit which reaches the antipodal
point after half its period, is unknotted and has self-linking number `-1`. Then `P` bounds a disk-like
global surface of section `D` whose interior is disjoint from `-D`: two points of the closed disk have
antipodal images exactly when they are opposite points of the boundary circle. -/
theorem exists_antipodal_disk_section (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (heven : ∀ x, H (-x) = H x) (hdc : IsDynamicallyConvex H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (hsym : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (hu : IsUnknotted H P) (hsl : HasSelfLinkingNumber H P (-1)) :
    ∃ e : Plane → R4, IsDiskLikeGlobalSectionMap H P e ∧
      ∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk,
        (e u = -e v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u) := by sorry

end HryniewiczCriterion
