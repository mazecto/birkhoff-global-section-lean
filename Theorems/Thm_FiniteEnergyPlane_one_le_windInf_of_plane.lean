import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Remark 3.20: a finite-energy `J̃`-holomorphic plane whose puncture
`∞` is nondegenerate in the sense of Definition 2.9 has `wind_∞ ≥ 1`. -/
theorem one_le_windInf_of_plane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (P : ReebOrbit H)
    (hnd : IsNondegenerateEnd H u cylInf P 1) :
    ∃ k : ℤ, 1 ≤ k ∧ HasWindInfAt H u cylInf 1 k := by
  sorry

end FiniteEnergyPlane
