import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Solvability up to small errors at the punctures.** Let `T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`,
where `Γ₀` is a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`,
and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Suppose that at each puncture the operator is asymptotic to `∂ₛ + J₀ ∂ₜ + S(t)` in some frame, and that the
asymptotic operator `-J₀ ∂ₜ - S` is nondegenerate. Then for every `η > 0` there are
`r > 0` and `C` such that every `g ∈ cylW1p Γ₀` admits `v ∈ cylW2p Γ₀` with
`‖T v - g‖ ≤ η ‖g‖ + C ‖g‖_{L⁴}`, the last norm being taken over the points at distance at least `r` from `Γ₀`. -/
theorem exists_norm_sub_le_add_of_isCROperator_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) (η : ℝ) (hη : 0 < η) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ g : cylW1p Γ₀, ∃ v : cylW2p Γ₀, ‖T v - g‖ ≤ η * ‖g‖ +
      C * (eLpNorm ({z : ℂ | ∀ w ∈ Γ₀, r ≤ ‖z - w‖}.indicator
        ⇑(g : CylJet1 Γ₀).1) 4 (cylDiskMeasure Γ₀)).toReal := by
  sorry

end FiniteEnergyPlane
