import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Every element `x = (v, w Dv, w² D²v)`, `w = cylWeight Γ₀`, of `cylW2p Γ₀` has a representative `v`
that is bounded and `C¹` on the closed unit disk minus `Γ₀`, and real on the unit circle. -/
theorem exists_contDiffOn_rep_cylW2p (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (x : cylW2p Γ₀) :
    ∃ (v : ℂ → ℂ) (C : ℝ), ContDiffOn ℝ 1 v (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ ≤ C) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, (v z).im = 0) ∧
      ⇑(x : CylJet2 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] v ∧
      ⇑(x : CylJet2 Γ₀).2.1 =ᵐ[cylDiskMeasure Γ₀]
        fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := by
  sorry

end FiniteEnergyPlane
