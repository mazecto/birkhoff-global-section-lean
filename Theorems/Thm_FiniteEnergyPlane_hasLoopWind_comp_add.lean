import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The winding number of a loop in `ℂ \ {0}` is unchanged by a shift `t ↦ t + d` of its
parameter. -/
theorem hasLoopWind_comp_add {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) (d : ℝ) :
    HasLoopWind (fun t => f (t + d)) k := by
  sorry

end FiniteEnergyPlane
