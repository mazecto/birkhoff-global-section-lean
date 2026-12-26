import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Real

/-- The tube map `(τ, h) ↦ proj (x(τ) + h)`, `h ∈ ξ_{x(τ)}`, around a periodic Reeb orbit
`P = (x, T)` on a strictly star-shaped level is locally injective, uniformly along `P`: there are
`ε, ρ > 0` such that `proj (x(τ) + h) = proj (x(τ') + h')` with `|τ - τ'| ≤ ε`, `h ∈ ξ_{x(τ)}`,
`h' ∈ ξ_{x(τ')}` and `‖h‖, ‖h'‖ ≤ ρ` forces `τ = τ'` and `h = h'`. -/
theorem eq_of_proj_add_eq_proj_add {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) :
    ∃ ε > 0, ∃ ρ > 0, ∀ (τ τ' : ℝ) (h h' : V n), |τ - τ'| ≤ ε →
      IsInXi H (P.x τ) h → IsInXi H (P.x τ') h' → ‖h‖ ≤ ρ → ‖h'‖ ≤ ρ →
      proj H (P.x τ + h) = proj H (P.x τ' + h') → τ = τ' ∧ h = h' := by
  sorry

end FiniteEnergyPlane
