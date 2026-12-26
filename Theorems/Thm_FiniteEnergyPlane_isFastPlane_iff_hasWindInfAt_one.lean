import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz, Definition 2.14 and Hryniewicz (Trans. AMS 2012), § 1: a finite-energy
`J̃`-holomorphic plane whose puncture `∞` is nondegenerate with a prime asymptotic limit `P` is fast
if and only if `wind_∞ = 1`. -/
theorem isFastPlane_iff_hasWindInfAt_one (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (P : ReebOrbit H) (hP : P.IsPrime)
    (hnd : IsNondegenerateEnd H u cylInf P 1) :
    IsFastPlane H J u ↔ HasWindInfAt H u cylInf 1 1 := by
  sorry

end FiniteEnergyPlane
