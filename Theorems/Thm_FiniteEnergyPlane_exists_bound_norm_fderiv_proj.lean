import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Set

/-- The derivative of the radial projection to a strictly star-shaped level is bounded on every
closed annulus `a ≤ ‖y‖ ≤ b` with `a > 0`. -/
theorem exists_bound_norm_fderiv_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (a b : ℝ) (ha : 0 < a) :
    ∃ N : ℝ, ∀ y : V n, a ≤ ‖y‖ → ‖y‖ ≤ b → ‖fderiv ℝ (proj H) y‖ ≤ N := by
  sorry

end FiniteEnergyPlane
