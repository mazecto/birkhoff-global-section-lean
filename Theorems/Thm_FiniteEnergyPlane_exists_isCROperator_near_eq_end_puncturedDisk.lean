import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `T : cylW2p Γ₀ → cylW1p Γ₀` be a real Cauchy–Riemann operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)` on a
punctured disk, asymptotic at each `w₀ ∈ Γ₀` to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in the frame `N_{w₀}`. Then
arbitrarily close to `T` in operator norm there is an operator `T'` of the same kind, with the same
fibre orientation, which near each puncture is equal to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in the frame `N_{w₀}`. -/
theorem exists_isCROperator_near_eq_end_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (E' B' : ℂ → ℂ →L[ℝ] ℂ) (T' : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀),
      IsCRCoeff Γ₀ σ E' B' ∧ IsCROperator Γ₀ E' B' T' ∧ ‖T' - T‖ < ε ∧
      ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E' (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E' B' w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))) := by
  sorry

end FiniteEnergyPlane
