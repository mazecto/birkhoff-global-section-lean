import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `T : cylW2p Γ₀ → cylW1p Γ₀` be a real Cauchy–Riemann operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)` of fibre
orientation `σ = ±1` on a punctured disk, equal near each `w₀ ∈ Γ₀` to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in a
frame `N_{w₀}` whose first vector has winding number `d w₀`. Suppose that every eigenvalue of
`-J₀ ∂ₜ - S_{w₀}` of winding number `k w₀` is positive, and that `∑ (σ d w₀ + k w₀) ≤ 0`. Then there is
a linear map `P` from a space of dimension `2 · #Γ₀` to `cylW1p Γ₀` such that the kernel of
`(c, x) ↦ P c + T x` has dimension at most one. -/
theorem exists_rank_ker_coprod_le_one_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hS : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsSymLoop (S w₀) ∧
      ∀ i j, ContDiff ℝ ∞ (fun t => S w₀ t i j))
    (hN : ∀ w₀ ∈ Γ₀, ContDiff ℝ ∞ (N w₀) ∧ Function.Periodic (N w₀) 1 ∧
      ∀ t, Function.Injective (N w₀ t))
    (hEnd : ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))))
    (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hk : ∀ w₀ ∈ Γ₀, ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (k w₀) → 0 < μ)
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0) :
    ∃ P : (Γ₀ → Fin 2 → ℝ) →L[ℝ] cylW1p Γ₀, Module.rank ℝ (P.coprod T).ker ≤ 1 := by
  sorry

end FiniteEnergyPlane
