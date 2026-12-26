import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Boundary loops converging near a point of energy concentration meet almost every leaf. Let `e` be a
special spanning disk and `K` a compact set of parameters in the closed unit disk not containing `z₀`.
Let `u k` be embedded `J̃`-holomorphic disks whose boundary loops `t ↦ e(c k t)` lie in `e(K)` and wind
once around `e z₀`. Let `z* = e^{2πi t₀}`, `γ > 0` and `0 < s < r`. Assume that `u k` converges in
`C^∞_loc` on the closed disk within distance `r` of `z*`, minus `z*`, up to the unit circle, to a map
`v` that is `J̃`-holomorphic with finite energy in the open disk there and maps the unit circle there
into `e(K)`; that `v` agrees off `z*` with a map `w` smooth on the closed disk within distance `s` of
`z*`; and that for every `δ > 0` the `dλ`-energy of `u k` on the open disk within distance `δ` of `z*`
eventually exceeds `γ`. Then for every `δ > 0`, eventually there is `θ` such that every circle point
`e^{2πi(θ + s')}` with `0 ≤ s' ≤ 1 - δ` lies on the leaf of some `c k t` with `|t - t₀| < δ`. -/
theorem eventually_sameLeaf_cover_of_tendsto_smooth_limit (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ γ : ℝ) (hγ : 0 < γ)
    (hconc : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (u k))
    (r : ℝ) (hr : 0 < r) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}))
    (hv₀ : ∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v)
    (hE : energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K)
    (hlim : TendstoCInftyLocWithin u v (closedBall 0 1)
      ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀}))
    (s : ℝ) (hs : 0 < s) (hsr : s < r) (w : ℂ → V 1)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ closedBall (ccwLoop 1 t₀) s))
    (hwv : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall (ccwLoop 1 t₀) s, z ≠ ccwLoop 1 t₀ → w z = v z) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s' ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s')) := by
  sorry

end FiniteEnergyPlane
