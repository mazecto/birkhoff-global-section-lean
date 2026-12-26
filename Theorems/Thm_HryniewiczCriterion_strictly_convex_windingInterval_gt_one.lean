import Definitions.Def_HryniewiczCriterion_ConleyZehnder

namespace HryniewiczCriterion

/-- Hofer–Wysocki–Zehnder, Ann. of Math. 148 (1998), Theorem 3.4, in winding form
(Hryniewicz, arXiv:1105.2077, pp. 2 and 5–6): on a strictly convex, strictly star-shaped
level in `ℝ⁴`, every vector of `ξ` turns strictly more than once under the linearized
flow along any periodic orbit, i.e. the winding interval lies in `(1, ∞)`. -/
theorem strictly_convex_windingInterval_gt_one (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (hC : IsStrictlyConvexLevel H)
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y) :
    ∀ d ∈ windingInterval (linearizedXiPath H P Y), 1 < d := by sorry

end HryniewiczCriterion
