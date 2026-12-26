import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace DbarRegularity

/-- Derivative bounds for a family of operator-valued functions evaluated along fixed maps,
uniform in the family. Let `U ⊆ E` be open and `ψ : E → F`, `u : E → G` be `Cⁿ` on `U`, with the
derivatives of `ψ` of orders `1, …, n` bounded by `A` and those of `u` of orders `0, …, n` bounded by
`B` on `U`. Then there is a constant `c ≥ 0` such that, for every `Cⁿ` map `L : F → (G →L[ℝ] K)`, every
`ε` and every `x ∈ U` at which the derivatives of `L` of order `≤ n` at `ψ x` are bounded by `ε`, the
derivatives of order `≤ n` of `y ↦ L (ψ y) (u y)` at `x` are bounded by `c ε`. -/
theorem exists_norm_iteratedFDeriv_clm_comp_apply_le {E F G K : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] (U : Set E) (hU : IsOpen U) (n : ℕ)
    (ψ : E → F) (u : E → G) (hψ : ContDiffOn ℝ n ψ U) (hu : ContDiffOn ℝ n u U) (A B : ℝ)
    (hψb : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i ψ x‖ ≤ A)
    (hub : ∀ x ∈ U, ∀ i ≤ n, ‖iteratedFDeriv ℝ i u x‖ ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L : F → G →L[ℝ] K, ContDiff ℝ n L → ∀ ε : ℝ, ∀ x ∈ U,
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i L (ψ x)‖ ≤ ε) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun y => L (ψ y) (u y)) x‖ ≤ c * ε := by
  sorry

end DbarRegularity
