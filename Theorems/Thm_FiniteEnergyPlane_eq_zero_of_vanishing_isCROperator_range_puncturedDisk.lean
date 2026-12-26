import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Unique continuation for the cokernel of a real Cauchy–Riemann operator on a punctured disk. Let `E, B` be
smooth coefficients on a neighbourhood of the closed unit disk minus `Γ₀`, and `T : cylW2p Γ₀ → cylW1p Γ₀` the
operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`. Let `ℓ` be a continuous linear functional on
`cylW1p Γ₀` that is bounded in the `L⁴` norm of the first component of the weighted 1-jet. If `ℓ` vanishes on the
range of `T` and on the 1-jets of all smooth functions supported in some nonempty open subset of the open punctured
disk, then `ℓ = 0`. -/
theorem eq_zero_of_vanishing_isCROperator_range_puncturedDisk (Γ₀ : Finset ℂ) (σ : ℤ)
    (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B) (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀)
    (hT : IsCROperator Γ₀ E B T) (ℓ : cylW1p Γ₀ →L[ℝ] ℝ)
    (hbd : ∃ M : ℝ, ∀ g : cylW1p Γ₀, |ℓ g| ≤ M * ‖(g : CylJet1 Γ₀).1‖)
    (hrange : ∀ v : cylW2p Γ₀, ℓ (T v) = 0)
    (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hWs : W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    (hvan : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W → ∀ g : cylW1p Γ₀,
      (g : CylJet1 Γ₀) = cylJet1 Γ₀ f → ℓ g = 0) :
    ℓ = 0 := by
  sorry

end FiniteEnergyPlane
