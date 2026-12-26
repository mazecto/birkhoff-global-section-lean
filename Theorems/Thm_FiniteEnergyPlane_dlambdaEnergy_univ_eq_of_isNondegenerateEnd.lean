import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The total `dλ`-energy of a finite-energy `J̃`-holomorphic plane with a nondegenerate end at `∞`
(Hryniewicz, Definition 2.9, sign `+1`) asymptotic to the periodic Reeb orbit `P` is the period of
`P`. -/
theorem dlambdaEnergy_univ_eq_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u)
    (P : ReebOrbit H) (hnd : IsNondegenerateEnd H u cylInf P 1) :
    dlambdaEnergy H Set.univ u = ENNReal.ofReal P.T := by
  sorry

end FiniteEnergyPlane
