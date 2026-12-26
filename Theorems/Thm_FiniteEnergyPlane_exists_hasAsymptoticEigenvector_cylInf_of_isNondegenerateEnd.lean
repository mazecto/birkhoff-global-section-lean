import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz, Theorem 2.11 at the puncture `∞` of a plane in `ℝ⁴`: let `u` be a finite-energy
`J̃`-holomorphic plane whose puncture `∞` is nondegenerate (Definition 2.9) with asymptotic limit
`P`, in the cylindrical coordinates `cylInf`. Then `u` has an asymptotic eigenvalue `μ` and an
asymptotic eigenvector `v` of `A_P` at `∞`, in the same coordinates. -/
theorem exists_hasAsymptoticEigenvector_cylInf_of_isNondegenerateEnd (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hfe : IsFiniteEnergyCurve H J Set.univ u) (huP : IsNondegenerateEnd H u cylInf P 1) :
    ∃ (μ : ℝ) (v : ℝ → V 1), HasAsymptoticEigenvector H J u cylInf P 1 μ v := by
  sorry

end FiniteEnergyPlane
