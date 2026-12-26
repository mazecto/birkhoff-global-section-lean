import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Half-plane limits of `J̃`-holomorphic half-disks with boundary on `e(K)`. Let `e` embed the
disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no zero of the characteristic
field of `e`. Let `R k → ∞` and let `v k` be smooth and nonvanishing on the closed half-disk
`{0 ≤ Im z, |z| < R k}`, `J̃`-holomorphic on its interior, with real boundary points mapped into
`e(K)`, energy at most `C`, and `|∇v k| ≤ 2`. Suppose `|∇v k (p k)| ≥ 1/2` at interior points
`p k` with `|p k| ≤ D`. Then a subsequence has a limit `w` on the closed upper half-plane: `w` is
smooth, nonvanishing, `J̃`-holomorphic with energy at most `C` on the open half-plane, maps real
points into `e(K)`, has `|∇w| ≤ 2`, is nonconstant, and its `dλ`-energy on each half-disk is at
most the `liminf` of those of the subsequence. -/
theorem exists_halfPlane_of_gradNorm_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (C : ℝ) (hC : ∀ k, energy H {z | 0 < z.im ∧ ‖z‖ < R k} (v k) ≤ ENNReal.ofReal C)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (D : ℝ) (p : ℕ → ℂ) (hp : ∀ k, 0 < (p k).im ∧ ‖p k‖ ≤ D)
    (hp1 : ∀ k, 1 ≤ 2 * gradNorm H (v k) (p k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      energy H {z | 0 < z.im} w ≤ ENNReal.ofReal C ∧ (∀ x : ℝ, w x ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ 2) ∧
      (∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) ∧
      ∀ r : ℝ, dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} w ≤
        liminf (fun j => dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} (v (φ j))) atTop := by
  sorry

end FiniteEnergyPlane
