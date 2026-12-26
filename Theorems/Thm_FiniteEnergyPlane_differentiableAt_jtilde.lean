import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The symplectization structure `Jtilde H J` is differentiable at every `y ≠ 0` at whose radial
projection `proj H y` the field `J` is differentiable. -/
theorem differentiableAt_jtilde (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0)
    (hJ : DifferentiableAt ℝ J (proj H y)) : DifferentiableAt ℝ (Jtilde H J) y := by
  sorry

end FiniteEnergyPlane
