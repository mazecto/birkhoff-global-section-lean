import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `C^∞_loc` compactness of `J̃`-holomorphic half-strips with both edges on `e(K)`, up to the
edges. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no
zero of the characteristic field of `e`. Let `R k → ∞` and let `v k` be smooth and nonvanishing on
the closed half-strip `{0 ≤ Im z ≤ π, Re z < R k}`, `J̃`-holomorphic on its interior, with both
edges `x` and `x + iπ` (`x < R k` real) mapped into `e(K)`, and `|∇v k| ≤ C` on the interior. Then a
subsequence converges, with all derivatives taken within the closed strip `{0 ≤ Im z ≤ π}`,
uniformly on every compact subset of the closed strip, to a map `w` that is smooth and
nonvanishing on the closed strip, `J̃`-holomorphic on the open strip, maps both edges into
`e(K)`, and satisfies `|∇w| ≤ C` on the open strip. -/
theorem exists_subseq_tendsto_strip_of_gradNorm_le (H : V 1 → ℝ)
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1,
      ContDiffOn ℝ ∞ w {z | 0 ≤ z.im ∧ z.im ≤ π} ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π} w ∧
      (∀ x : ℝ, w x ∈ e '' K ∧ w (x + π * Complex.I) ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C) ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}, IsCompact Q → ∀ m : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ m (v (φ j)) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π})
        (iteratedFDerivWithin ℝ m w {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}) atTop Q := by
  sorry

end FiniteEnergyPlane
