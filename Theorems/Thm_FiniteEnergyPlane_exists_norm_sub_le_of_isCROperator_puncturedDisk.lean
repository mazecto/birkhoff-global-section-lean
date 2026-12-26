import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Real Cauchy–Riemann operators on a punctured disk are onto up to an `L⁴`-bounded error.** Let
`T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`, where `Γ₀` is
a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`, and `w^k ‖D^k E‖`,
`w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Then for some `C₁`,
every `g ∈ cylW1p Γ₀` admits `v ∈ cylW2p Γ₀` with `‖v‖ ≤ C₁ ‖g‖`, with `‖v‖_{L⁴}, ‖w Dv‖_{L⁴} ≤ C₁ ‖g‖_{L⁴}`
and with `‖T v - g‖ ≤ C₁ ‖g‖_{L⁴}`, where `‖g‖_{L⁴}` is the norm of the first component of the jet `g`. -/
theorem exists_norm_sub_le_of_isCROperator_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) :
    ∃ C₁ : ℝ, ∀ g : cylW1p Γ₀, ∃ v : cylW2p Γ₀, ‖v‖ ≤ C₁ * ‖g‖ ∧
      ‖(v : CylJet2 Γ₀).1‖ ≤ C₁ * ‖(g : CylJet1 Γ₀).1‖ ∧
      ‖(v : CylJet2 Γ₀).2.1‖ ≤ C₁ * ‖(g : CylJet1 Γ₀).1‖ ∧
      ‖T v - g‖ ≤ C₁ * ‖(g : CylJet1 Γ₀).1‖ := by
  sorry

end FiniteEnergyPlane
