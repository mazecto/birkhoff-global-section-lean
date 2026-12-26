import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **A priori estimate near a puncture with nondegenerate asymptotics.** Let `T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`,
where `Γ₀` is a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`,
and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Suppose that at `w₀ ∈ Γ₀` the
operator is asymptotic to `∂ₛ + J₀ ∂ₜ + S(t)` in some frame and that `-J₀ ∂ₜ - S` is nondegenerate. Then there are
`r > 0` and `C` with `‖v‖ ≤ C ‖T v‖` for the jets of all smooth `v`, real on the unit circle, vanishing near `Γ₀`
and at distance at least `r` from `w₀`. -/
theorem norm_le_of_isCROperator_of_support_near_puncture (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (S : ℝ → CauchyRiemannIndex.Mat 1)
    (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (hSN : IsCRAsymptotic E B w₀ S N)
    (hnd : CauchyRiemannIndex.IsNondegenerate S) :
    ∃ (r C : ℝ), 0 < r ∧ ∀ (v : ℂ → ℂ) (x : cylW2p Γ₀), v ∈ cylTestSections Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w₀‖ → v z = 0) → (x : CylJet2 Γ₀) = cylJet2 Γ₀ v → ‖x‖ ≤ C * ‖T x‖ := by
  sorry

end FiniteEnergyPlane
