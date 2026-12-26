import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform `C^m` bounds up to both edges for `J̃`-holomorphic half-strips with both edges on
`e(K)`. Under the hypotheses of `exists_subseq_tendsto_strip_of_gradNorm_le` (half-strips
`{0 ≤ Im z ≤ π, Re z < R k}` with `R k → ∞`, smooth, nonvanishing, `J̃`-holomorphic inside, both
edges in `e(K)`, `|∇v k| ≤ C` inside), for every compact subset `Q` of the closed strip
`{0 ≤ Im z ≤ π}` and every `m`, the `m`-th derivatives of `v k` within the closed strip are bounded
on `Q` uniformly in all large `k`. -/
theorem exists_bound_iteratedFDerivWithin_strip_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J)
      {z | 0 < z.im ∧ z.im < π ∧ z.re < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ e '' K ∧ v k (x + π * Complex.I) ∈ e '' K)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}, IsCompact Q → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∀ z ∈ Q, ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
