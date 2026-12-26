import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Half-plane limits of pseudoholomorphic half-disks with boundary on a disk in `S`, with uniform
convergence. Let `e` embed a disk of radius `ρ > 1` into `S`, and `K ⊆ ball 0 ρ` compact without zeros of
the characteristic field. Let `v k` be smooth `J̃`-holomorphic maps on the half-disks
`{0 ≤ Im z, |z| < R k}` with `R k → ∞`, real boundary values in `e(K)`, Hofer energy at most `C`,
`|∇(v k)| ≤ 2`, and `|∇(v k)(p k)| ≥ δ > 0` at points `p k` of the open upper half-plane with `|p k| ≤ D`.
Then a subsequence converges uniformly on every compact subset of the closed upper half-plane to a
smooth nonconstant `J̃`-holomorphic map `w` of the closed upper half-plane with real boundary values in
`e(K)`, energy at most `C`, `|∇w| ≤ 2`, and `dλ`-energy on half-disks bounded by the `liminf`. -/
theorem exists_halfPlane_limit_of_gradNorm_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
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
    (δ : ℝ) (hδ : 0 < δ) (hp1 : ∀ k, δ ≤ gradNorm H (v k) (p k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      energy H {z | 0 < z.im} w ≤ ENNReal.ofReal C ∧ (∀ x : ℝ, w x ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ 2) ∧
      (∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) ∧
      (∀ r : ℝ, dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} w ≤
        liminf (fun j => dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} (v (φ j))) atTop) ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q →
        TendstoUniformlyOn (fun j => v (φ j)) w atTop Q := by
  sorry

end FiniteEnergyPlane
