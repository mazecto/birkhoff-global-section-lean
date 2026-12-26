import Mathlib

namespace FiniteEnergyPlane

open Filter Topology Metric

/-- Let `K` be a compact subset of a pseudometric space, `δ > 0`, and `Φ : ℝ → X → E` such that for every
`z ∈ K` the curve `β ↦ Φ β z` has derivative `Φ' β z` at every `β ∈ (-δ, δ)`, with `(β, z) ↦ Φ' β z`
continuous on `[-δ, δ] × K`. Then the difference quotients `α⁻¹ (Φ α z - Φ 0 z)` converge to `Φ' 0 z`
uniformly for `z ∈ K` as `α → 0`, `α ≠ 0`. -/
theorem tendstoUniformlyOn_smul_sub_of_hasDerivAt {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set X) (hK : IsCompact K) (Φ Φ' : ℝ → X → E)
    (δ : ℝ) (hδ : 0 < δ)
    (hΦ : ∀ z ∈ K, ∀ β ∈ Set.Ioo (-δ) δ, HasDerivAt (fun t => Φ t z) (Φ' β z) β)
    (hΦ' : ContinuousOn (fun q : ℝ × X => Φ' q.1 q.2) (Set.Icc (-δ) δ ×ˢ K)) :
    TendstoUniformlyOn (fun α z => α⁻¹ • (Φ α z - Φ 0 z)) (Φ' 0) (𝓝[≠] 0) K := by
  sorry

end FiniteEnergyPlane
