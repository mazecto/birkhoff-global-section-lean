import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The period of the asymptotic limit of a nondegenerate end is determined by the end: if `u` is
nondegenerately asymptotic along the same end `e` with the same sign `ε ≠ 0` both to `P` and to `Q`,
then `P` and `Q` have the same period. -/
theorem T_eq_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (e : ℝ → ℝ → ℂ)
    (P Q : ReebOrbit H) (ε : ℝ) (hε : ε ≠ 0) (hP : IsNondegenerateEnd H u e P ε)
    (hQ : IsNondegenerateEnd H u e Q ε) : P.T = Q.T := by
  sorry

end FiniteEnergyPlane
