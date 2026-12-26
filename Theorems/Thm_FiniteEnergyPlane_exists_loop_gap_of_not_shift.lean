import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Two periodic Reeb orbits `P`, `Q` that are not time shifts of each other with the same period
have normalized loops `t ↦ P.x (P.T t + c)` and `t ↦ Q.x (Q.T t + c')` at `C⁰`-distance at least
`δ > 0` for all phases `c, c'`. -/
theorem exists_loop_gap_of_not_shift {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P Q : ReebOrbit H)
    (hPQ : ¬ (P.T = Q.T ∧ ∃ c : ℝ, ∀ τ : ℝ, P.x τ = Q.x (τ + c))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c c' : ℝ, ∃ t : ℝ,
      δ ≤ ‖P.x (P.T * t + c) - Q.x (Q.T * t + c')‖ := by
  sorry

end FiniteEnergyPlane
