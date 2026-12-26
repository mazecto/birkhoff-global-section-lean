import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform local `C^m` bounds at boundary points, along a subsequence, for `J̃`-holomorphic half-disks with
boundary on `e(K)`. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no
zero of the characteristic field of `e`. Let `R k → ∞` and let `v k` be `C^∞` and nonvanishing on the closed
half-disk `{0 ≤ Im z, |z| < R k}`, `J̃`-holomorphic on its interior, with real boundary points mapped into
`e(K)` and `|∇v k| ≤ 2` on the interior. Then for every real `x₀` there are a subsequence `v (ψ j)` and a
radius `δ > 0` such that, for each `m`, the `m`-th derivative of `v (ψ j)` within the closed upper half-plane
is bounded on the half-ball `{0 ≤ Im z, |z - x₀| < δ}` uniformly in all sufficiently large `j`. -/
theorem exists_subseq_bound_iteratedFDerivWithin_halfBall_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (x₀ : ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ j in atTop, ∀ z : ℂ, 0 ≤ z.im →
      ‖z - x₀‖ < δ → ‖iteratedFDerivWithin ℝ m (v (ψ j)) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
