import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `C^∞` exponential decay at rate `b` implies `C^∞` exponential decay at every smaller rate
`b' ≤ b`. -/
theorem expDecayCInfty_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {b b' : ℝ} (hf : ExpDecayCInfty f b) (hbb : b' ≤ b) :
    ExpDecayCInfty f b' := by
  sorry

end FiniteEnergyPlane
