import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Uniqueness of Reeb trajectories on a strictly star-shaped level: if two periodic Reeb orbits
`P = (x, T)` and `Q = (y, T')` meet, `y(τ₁) = x(τ₂)`, then `y(τ) = x(τ + τ₂ - τ₁)` for all `τ`. -/
theorem ReebOrbit.apply_eq_apply_add_of_apply_eq {n : ℕ} {H : V n → ℝ}
    (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H) {τ₁ τ₂ : ℝ} (h : Q.x τ₁ = P.x τ₂) :
    ∀ τ, Q.x τ = P.x (τ + (τ₂ - τ₁)) := by
  sorry

end FiniteEnergyPlane
