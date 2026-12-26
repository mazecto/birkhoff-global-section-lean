import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- The characteristic field of a smooth disk is smooth. -/
theorem contDiff_charField (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (charField e) := by
  sorry

end FiniteEnergyPlane
