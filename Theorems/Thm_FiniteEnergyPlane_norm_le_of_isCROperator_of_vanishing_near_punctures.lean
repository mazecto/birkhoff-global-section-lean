import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Theorems.Thm_FiniteEnergyPlane_norm_le_of_isCROperator_puncturedDisk

section




namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

private theorem norm_le_of_isCROperator_of_vanishing_near_punctures_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (v : ℂ → ℂ) (x : cylW2p Γ₀), v ∈ cylTestSections Γ₀ →
      (∀ z : ℂ, (∃ w ∈ Γ₀, ‖z - w‖ < r) → v z = 0) → (x : CylJet2 Γ₀) = cylJet2 Γ₀ v →
      ‖x‖ ≤ C * (‖T x‖ + ‖(x : CylJet2 Γ₀).1‖ + ‖(x : CylJet2 Γ₀).2.1‖) := by
  obtain ⟨C, hC⟩ := norm_le_of_isCROperator_puncturedDisk Γ₀ hΓ₀ σ E B hEB hbd T hT
  exact ⟨C, fun v x hv _ hx => hC v x hv hx⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

private theorem solution (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (v : ℂ → ℂ) (x : cylW2p Γ₀), v ∈ cylTestSections Γ₀ →
      (∀ z : ℂ, (∃ w ∈ Γ₀, ‖z - w‖ < r) → v z = 0) → (x : CylJet2 Γ₀) = cylJet2 Γ₀ v →
      ‖x‖ ≤ C * (‖T x‖ + ‖(x : CylJet2 Γ₀).1‖ + ‖(x : CylJet2 Γ₀).2.1‖) :=
  norm_le_of_isCROperator_of_vanishing_near_punctures_aux Γ₀ hΓ₀ σ E B hEB hbd T hT r hr

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **A priori estimate away from the punctures.** Let `T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`,
where `Γ₀` is a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`,
and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Then for every
`r > 0` there is `C` with `‖v‖ ≤ C (‖T v‖ + ‖v‖_{L⁴} + ‖w Dv‖_{L⁴})` for the jets of all smooth `v`, real on
the unit circle, vanishing at distance less than `r` from `Γ₀`. -/
theorem norm_le_of_isCROperator_of_vanishing_near_punctures (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (v : ℂ → ℂ) (x : cylW2p Γ₀), v ∈ cylTestSections Γ₀ →
      (∀ z : ℂ, (∃ w ∈ Γ₀, ‖z - w‖ < r) → v z = 0) → (x : CylJet2 Γ₀) = cylJet2 Γ₀ v →
      ‖x‖ ≤ C * (‖T x‖ + ‖(x : CylJet2 Γ₀).1‖ + ‖(x : CylJet2 Γ₀).2.1‖) := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB hbd T hT r hr
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
