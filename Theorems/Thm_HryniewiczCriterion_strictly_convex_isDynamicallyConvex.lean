import Definitions.Def_HryniewiczCriterion_ConleyZehnder

namespace HryniewiczCriterion

/-- Hofer–Wysocki–Zehnder (cited in Hryniewicz, p. 2): the flow on a strictly convex,
strictly star-shaped energy surface in `ℝ⁴` is dynamically convex. -/
theorem strictly_convex_isDynamicallyConvex (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (hC : IsStrictlyConvexLevel H) :
    IsDynamicallyConvex H := by sorry

end HryniewiczCriterion
