import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- For every integer `k`, the loop `t ↦ (e^{2πit})^k` has winding number `k`. -/
theorem hasLoopWind_ccwLoop_zpow (k : ℤ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  sorry

end FiniteEnergyPlane
