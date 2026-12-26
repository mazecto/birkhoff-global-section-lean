import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- A function that is continuous on the closed unit disk minus the finite set `Γ₀` and is `O(|z - w|^β)`
for some `β > 0` near each `w ∈ Γ₀` is in `L⁴(cylDiskMeasure Γ₀)`. -/
theorem memLp_cylDiskMeasure_of_rpow_bound (Γ₀ : Finset ℂ) {F : Type} [NormedAddCommGroup F]
    (g : ℂ → F) (hg : ContinuousOn g (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)))
    (hb : ∀ w ∈ Γ₀, ∃ ε > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ z : ℂ, 0 < ‖z - w‖ →
      ‖z - w‖ < ε → ‖g z‖ ≤ K * ‖z - w‖ ^ β) :
    MemLp g 4 (cylDiskMeasure Γ₀) := by
  sorry

end FiniteEnergyPlane
