import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Theorems.Thm_FiniteEnergyPlane_norm_le_of_isCROperator_puncturedDisk



namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

theorem norm_le_of_isCROperator_of_vanishing_near_punctures_aux (Γ₀ : Finset ℂ)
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

theorem solution (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (v : ℂ → ℂ) (x : cylW2p Γ₀), v ∈ cylTestSections Γ₀ →
      (∀ z : ℂ, (∃ w ∈ Γ₀, ‖z - w‖ < r) → v z = 0) → (x : CylJet2 Γ₀) = cylJet2 Γ₀ v →
      ‖x‖ ≤ C * (‖T x‖ + ‖(x : CylJet2 Γ₀).1‖ + ‖(x : CylJet2 Γ₀).2.1‖) :=
  norm_le_of_isCROperator_of_vanishing_near_punctures_aux Γ₀ hΓ₀ σ E B hEB hbd T hT r hr
