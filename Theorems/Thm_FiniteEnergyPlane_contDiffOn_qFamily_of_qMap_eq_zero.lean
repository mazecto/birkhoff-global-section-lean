import Definitions.Def_FiniteEnergyPlane_QMember

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Near `0`, the family of plane maps along a smooth curve of zeros of `qMap` is jointly `C^n` in
`(z, t)` for every `n`. -/
theorem contDiffOn_qFamily_of_qMap_eq_zero (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b Jbar Jinf Sinf)
    (δ δT : ℝ) (hδ : δ < 0) (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ)
    (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ∀ r > 0, ∀ γ : ℝ → QDom, ContDiffOn ℝ ∞ γ (Ioo (-r) r) →
      (∀ t ∈ Ioo (-r) r, γ t ∈ ball (0 : QDom) ε ∧ qMap Jbar χT χN β (γ t) = 0) →
      ∀ n : ℕ, ContDiffOn ℝ n (qFamily χT χN β γ) (univ ×ˢ Ioo (-r) r) := by
  sorry

end FiniteEnergyPlane
