import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform `C^m` bounds up to the boundary for `J̃`-holomorphic half-disks with boundary on
`e(K)`, along a subsequence. Let `e` embed the disk of radius `ρ` into `S`, let `K ⊆ B_ρ` be
compact with no zero of the characteristic field of `e`, and let `K' ⊆ ℝ²ⁿ⁺² \ {0}` be compact.
Suppose that for all large `k` the map `v k` is smooth on the closed half-disk
`{Im z ≥ 0, |z - x₀| < 2}`, `J̃`-holomorphic on its interior, maps it into `K'`, maps the real
segment `|x - x₀| < 2` into `e(K)`, and has `‖Dv k‖ ≤ C` on the interior. Then along a subsequence,
for some `δ > 0` and every `m`, the `m`-th derivatives within the closed upper half-plane are
bounded on `{Im z ≥ 0, |z - x₀| < δ}` uniformly in all large indices. -/
theorem exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (x₀ : ℝ)
    (K' : Set (V 1)) (hK'c : IsCompact K') (hK'0 : K' ⊆ {y | y ≠ 0}) (C : ℝ)
    (hv : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (v k) {z : ℂ | 0 ≤ z.im ∧ ‖z - x₀‖ < 2})
    (hhol : ∀ᶠ k in atTop,
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z : ℂ | 0 < z.im ∧ ‖z - x₀‖ < 2} (v k))
    (hb : ∀ᶠ k in atTop, ∀ x : ℝ, |x - x₀| < 2 → v k x ∈ e '' K)
    (hmaps : ∀ᶠ k in atTop, Set.MapsTo (v k) {z : ℂ | 0 ≤ z.im ∧ ‖z - x₀‖ < 2} K')
    (hder : ∀ᶠ k in atTop, ∀ z : ℂ, 0 < z.im → ‖z - x₀‖ < 2 → ‖fderiv ℝ (v k) z‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ j in atTop, ∀ z : ℂ, 0 ≤ z.im →
      ‖z - x₀‖ < δ → ‖iteratedFDerivWithin ℝ m (v (ψ j)) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
