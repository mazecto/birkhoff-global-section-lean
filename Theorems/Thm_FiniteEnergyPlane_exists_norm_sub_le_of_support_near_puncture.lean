import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Solvability in `L⁴` near a puncture with nondegenerate asymptotics.** Let `T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`,
where `Γ₀` is a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`,
and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Suppose that at `w₀ ∈ Γ₀`
the operator is asymptotic to `∂ₛ + J₀ ∂ₜ + S(t)` in some frame and that `-J₀ ∂ₜ - S` is nondegenerate. Then for every
`η > 0` there is `r > 0` such that for the jet `y` of any smooth `g` vanishing near `Γ₀` and at distance at least `r`
from `w₀` there is `x ∈ cylW2p Γ₀` with `‖T x - y‖_{L⁴} ≤ η ‖y‖_{L⁴}`, for the norms of the first components. -/
theorem exists_norm_sub_le_of_support_near_puncture (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (S : ℝ → CauchyRiemannIndex.Mat 1)
    (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (hSN : IsCRAsymptotic E B w₀ S N)
    (hnd : CauchyRiemannIndex.IsNondegenerate S) (η : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : ℂ → ℂ) (y : cylW1p Γ₀), g ∈ cylTestMaps Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w₀‖ → g z = 0) → (y : CylJet1 Γ₀) = cylJet1 Γ₀ g →
      ∃ x : cylW2p Γ₀, ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ ≤ η * ‖(y : CylJet1 Γ₀).1‖ := by
  sorry

end FiniteEnergyPlane
