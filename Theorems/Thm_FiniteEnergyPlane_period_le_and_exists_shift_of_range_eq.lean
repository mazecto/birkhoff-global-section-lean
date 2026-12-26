import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Two periodic Reeb orbits with the same image differ by a time shift. If `P` is prime and `Q` is a periodic Reeb orbit with the
same image, then `P.T ≤ Q.T` and `Q.x τ = P.x (τ + c)` for some `c`. -/
theorem period_le_and_exists_shift_of_range_eq {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (hP : P.IsPrime) (hPQ : Set.range Q.x = Set.range P.x) :
    P.T ≤ Q.T ∧ ∃ c : ℝ, ∀ τ : ℝ, Q.x τ = P.x (τ + c) := by
  sorry

end FiniteEnergyPlane
