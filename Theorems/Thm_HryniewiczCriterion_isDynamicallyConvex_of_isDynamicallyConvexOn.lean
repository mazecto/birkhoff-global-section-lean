import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity

namespace HryniewiczCriterion

/-- Two forms of dynamical convexity. Let `H` be a smooth function on `ℝ⁴`, in the coordinates
`(q₁, p₁, q₂, p₂)`, with strictly star-shaped level `{H = 1}`. Read `H` in the coordinates
`(z₁, z₂, w₁, w₂) = (p₁, p₂, q₁, q₂)`. If along every closed orbit on the level the linearized flow turns
every transverse vector by more than one full turn, measured in the quaternionic frame of the gradient,
then every periodic orbit on the level has Conley–Zehnder index at least `3` in the global frame of the
contact structure. -/
theorem isDynamicallyConvex_of_isDynamicallyConvexOn (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (h : BirkhoffGlobalSection.IsDynamicallyConvexOn
      (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1])
      {s | H ![s 2, s 0, s 3, s 1] = 1}) :
    IsDynamicallyConvex H := by sorry

end HryniewiczCriterion
