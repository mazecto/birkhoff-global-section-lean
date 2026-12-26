import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The characteristic field of a `C¹` map `e : ℂ → ℝ⁴` is continuous. -/
theorem continuous_charField (e : ℂ → V 1) (he : ContDiff ℝ 1 e) : Continuous (charField e) := by
  sorry

end FiniteEnergyPlane
