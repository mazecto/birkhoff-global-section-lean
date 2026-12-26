import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- A finite set of points of the open unit disk admits a common radius `r > 0` such that the closed
disk of radius `r` about each point lies in the open unit disk and contains no other point of the
set. -/
theorem exists_pos_closedBall_subset_ball_of_finset (Γ₀ : Finset ℂ)
    (h : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ Γ₀, closedBall z' r ⊆ ball 0 1 ∧
      ∀ z'' ∈ Γ₀, z'' ≠ z' → r ≤ dist z' z'' := by
  sorry

end FiniteEnergyPlane
