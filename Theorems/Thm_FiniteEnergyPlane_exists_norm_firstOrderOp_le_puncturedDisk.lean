import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- First-order operators `v ↦ A (w ∂ₓv) + C v`, `w = cylWeight Γ₀`, from `cylW2p Γ₀` to `cylW1p Γ₀`. If
`A, C` are smooth on a neighbourhood of the closed unit disk minus `Γ₀` and `‖A‖, w ‖DA‖, ‖C‖, w ‖DC‖`
are at most `δ` on the open punctured disk, the operator is bounded with norm at most `K δ`, where
`K` depends only on `Γ₀`. -/
theorem exists_norm_firstOrderOp_le_puncturedDisk (Γ₀ : Finset ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A C : ℂ → ℂ →L[ℝ] ℂ) (R δ : ℝ), 1 < R → 0 ≤ δ →
      ContDiffOn ℝ ∞ A (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) →
      ContDiffOn ℝ ∞ C (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖A z‖ ≤ δ ∧ cylWeight Γ₀ z * ‖fderiv ℝ A z‖ ≤ δ ∧
        ‖C z‖ ≤ δ ∧ cylWeight Γ₀ z * ‖fderiv ℝ C z‖ ≤ δ) →
      ∃ M : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀, ‖M‖ ≤ K * δ ∧
        ∀ x : cylW2p Γ₀, ⇑(M x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
          A z ((x : CylJet2 Γ₀).2.1 z ![1]) + C z ((x : CylJet2 Γ₀).1 z) := by
  sorry

end FiniteEnergyPlane
