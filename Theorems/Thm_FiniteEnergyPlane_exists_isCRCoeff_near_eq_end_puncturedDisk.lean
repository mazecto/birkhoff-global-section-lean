import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

/-- Let `E, B` be the coefficients of a real Cauchy–Riemann operator on a punctured disk, asymptotic at
each `w₀ ∈ Γ₀` to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in the frame `N_{w₀}`. For every `δ > 0` there are
coefficients `E', B'` of the same kind and fibre orientation which near each puncture are those of
`∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in the frame `N_{w₀}`, such that `E' - E` and `w • (B' - B)`, `w = cylWeight Γ₀`,
are bounded by `δ` on the open punctured disk together with `w` times their derivatives. -/
theorem exists_isCRCoeff_near_eq_end_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E' B' : ℂ → ℂ →L[ℝ] ℂ, IsCRCoeff Γ₀ σ E' B' ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖E' z - E z‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => E' z - E z) z‖ ≤ δ ∧
        ‖cylWeight Γ₀ z • (B' z - B z)‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => cylWeight Γ₀ z • (B' z - B z)) z‖ ≤ δ) ∧
      ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
        (E' (cylEndAt w₀ s t)).comp (N w₀ t) =
          (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
        (cylCRCoeff E' B' w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
          (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))) := by
  sorry

end FiniteEnergyPlane
