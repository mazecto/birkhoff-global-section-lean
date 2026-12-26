import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The winding number of a loop in `ℂ \ {0}` is unique. -/
theorem hasLoopWind_unique {f : ℝ → ℂ} {k k' : ℤ} (h : HasLoopWind f k)
    (h' : HasLoopWind f k') : k = k' := by
  sorry

end FiniteEnergyPlane
