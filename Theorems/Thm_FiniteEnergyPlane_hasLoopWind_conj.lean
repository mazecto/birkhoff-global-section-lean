import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Complex conjugation reverses the winding number of a loop in `ℂ \ {0}`. -/
theorem hasLoopWind_conj {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) :
    HasLoopWind (fun t => starRingEnd ℂ (f t)) (-k) := by
  sorry

end FiniteEnergyPlane
