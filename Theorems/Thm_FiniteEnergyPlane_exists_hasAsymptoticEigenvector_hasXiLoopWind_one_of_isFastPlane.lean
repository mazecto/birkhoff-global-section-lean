import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A fast finite-energy plane `u` with a nondegenerate end at `∞` asymptotic to `P` has, in the
cylindrical coordinates `cylInf`, an asymptotic eigenvalue `μ` with an asymptotic eigenvector `v`
of `A_P` whose winding number in the global frame of `ξ` is `1`. -/
theorem exists_hasAsymptoticEigenvector_hasXiLoopWind_one_of_isFastPlane (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) :
    ∃ (μ : ℝ) (v : ℝ → V 1), HasAsymptoticEigenvector H J u cylInf P 1 μ v ∧
      HasXiLoopWind P v 1 := by
  sorry

end FiniteEnergyPlane
