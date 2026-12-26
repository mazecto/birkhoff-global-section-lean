import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- A vector `w ∈ ξ_x` (`x ∈ S`) is recovered from its coordinates in Hryniewicz's global
frame: `w = a Z₁ + b Z₂` with `a + i b = xiCoordC H x w`. -/
theorem eq_xiCoordC_smul_xiFrame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x w : V 1}
    (hx : H x = 1) (hw : IsInXi H x w) :
    w = (xiCoordC H x w).re • ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x)) +
      (xiCoordC H x w).im • ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x)) := by
  sorry

end FiniteEnergyPlane
