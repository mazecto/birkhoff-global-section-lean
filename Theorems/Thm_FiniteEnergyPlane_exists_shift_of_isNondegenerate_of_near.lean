import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Local rigidity of a nondegenerate periodic Reeb orbit `P = (x, T)`, allowing the period to
vary: there is `r > 0` such that every periodic Reeb orbit `Q` with `|Q.T - T| < r` and
`‖Q.x 0 - x 0‖ < r` has period exactly `T` and is a time shift of `P`. -/
theorem exists_shift_of_isNondegenerate_of_near {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) :
    ∃ r : ℝ, 0 < r ∧ ∀ Q : ReebOrbit H, |Q.T - P.T| < r → ‖Q.x 0 - P.x 0‖ < r →
      Q.T = P.T ∧ ∃ c : ℝ, ∀ τ : ℝ, Q.x τ = P.x (τ + c) := by
  sorry

end FiniteEnergyPlane
