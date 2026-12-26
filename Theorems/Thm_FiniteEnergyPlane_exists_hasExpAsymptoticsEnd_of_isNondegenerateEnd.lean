import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A finite-energy plane with a nondegenerate positive puncture at `∞` over a Reeb orbit `P` (not
assumed nondegenerate) converges to the trivial cylinder over `P` exponentially fast in `C^∞`. -/
theorem exists_hasExpAsymptoticsEnd_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u)
    (P : ReebOrbit H) (huP : IsNondegenerateEnd H u cylInf P 1) :
    ∃ b > 0, HasExpAsymptoticsEnd H u cylInf P 1 b := by
  sorry

end FiniteEnergyPlane
