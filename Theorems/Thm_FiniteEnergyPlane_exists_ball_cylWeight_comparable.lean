import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric

/-- **Discs adapted to the cylindrical weight.** For a finite set `Γ₀` of punctures in the open
unit disk there is `κ ≥ 1` such that every point `z` of the punctured open disk lies in an open
disc `B(c, r)` contained in the open unit disk on which `cylWeight Γ₀` is comparable to the
radius: `r ≤ κ · cylWeight Γ₀ y` and `cylWeight Γ₀ y ≤ κ · r` for all `y ∈ B(c, r)`. -/
theorem exists_ball_cylWeight_comparable (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧
      z ∈ ball c r ∧ ball c r ⊆ ball (0 : ℂ) 1 ∧
      ∀ y ∈ ball c r, r ≤ κ * cylWeight Γ₀ y ∧ cylWeight Γ₀ y ≤ κ * r := by
  sorry

end FiniteEnergyPlane
