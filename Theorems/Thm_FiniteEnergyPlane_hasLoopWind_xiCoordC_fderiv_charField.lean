import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Along a loop `c` in the open unit disk winding once around the nicely elliptic point `z₀` of an
embedded disk `e` in `S`, the characteristic direction `De(c t) V(c t)` (`V` the characteristic
field) is a nonvanishing loop in `ξ` of winding number `1` in the global frame of `ξ`. -/
theorem hasLoopWind_xiCoordC_fderiv_charField (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ ball (0 : ℂ) 1)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    HasLoopWind (fun t => xiCoordC H (e (c t)) (fderiv ℝ e (c t) (charField e (c t)))) 1 := by
  sorry

end FiniteEnergyPlane
