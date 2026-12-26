import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` be a fast finite-energy plane in the symplectization of `S ⊂ ℝ⁴` and let `P` be a periodic
Reeb orbit such that `u` has a nondegenerate positive puncture over `P` at `∞`. Then `P` is prime:
Definition 2.14 only asserts that some asymptotic limit of `u` is prime, and this says that every
asymptotic limit of `u` at `∞` is. -/
theorem isPrime_of_isFastPlane_of_isNondegenerateEnd (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hfast : IsFastPlane H J u) (P : ReebOrbit H) (hnd : IsNondegenerateEnd H u cylInf P 1) :
    P.IsPrime := by
  sorry

end FiniteEnergyPlane
