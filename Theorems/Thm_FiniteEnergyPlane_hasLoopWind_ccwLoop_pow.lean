import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The loop `t ↦ (e^{2πit})^k` has winding number `k`. -/
theorem hasLoopWind_ccwLoop_pow (k : ℕ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  sorry

end FiniteEnergyPlane
