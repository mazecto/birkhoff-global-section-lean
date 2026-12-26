import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Index bound for real Cauchy–Riemann operators on a punctured disk with real boundary values
(compare Hofer–Wysocki–Zehnder (1999), *Properties III*, Lemma 11.1). Let `T : cylW2p Γ₀ → cylW1p Γ₀` be
a Fredholm operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)` with coefficients of fibre orientation `σ = ±1`, asymptotic at each
`w₀ ∈ Γ₀` to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in a frame `N_{w₀}` whose first vector has winding number `d w₀`.
Suppose that every eigenvalue of `-J₀ ∂ₜ - S_{w₀}` of winding number `k w₀` is positive, and that
`∑ (σ d w₀ + k w₀) ≤ 0`. Then the index of `T` is at most `1 - 2 · #Γ₀`. -/
theorem index_le_of_isCROperator_puncturedDisk (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (hF : T.IsFredholm)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hk : ∀ w₀ ∈ Γ₀, ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (k w₀) → 0 < μ)
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0) :
    FredholmBanach.index T ≤ 1 - 2 * (Γ₀.card : ℤ) := by
  sorry

end FiniteEnergyPlane
