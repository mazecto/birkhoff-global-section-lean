import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Boundary loops near a boundary point where `dλ`-energy concentrates meet almost every leaf. Let `e`
be a special spanning disk and `K` a compact set of parameters in the closed unit disk not containing
`z₀`. Let `u k` be embedded `J̃`-holomorphic disks whose boundary loops `t ↦ e(c k t)` lie in `e(K)` and
wind once around `e z₀`. Let `z* = e^{2πi t₀}` and `γ > 0`. Assume that near `z*`, on every compact subset
of the closed disk minus `z*`, `|∇(u k)|` is bounded at the points of the open disk uniformly in `k`, and
that for every `δ > 0` the `dλ`-energy of `u k` on the open disk within distance `δ` of `z*` eventually
exceeds `γ`. Then for every `δ > 0`, eventually there is `θ` such that every circle point
`e^{2πi(θ + s)}` with `0 ≤ s ≤ 1 - δ` lies on the leaf of some `c k t` with `|t - t₀| < δ`. -/
theorem eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ γ : ℝ) (hγ : 0 < γ)
    (hbd : ∃ r > 0, ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M)
    (hconc : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (u k)) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s)) := by
  sorry

end FiniteEnergyPlane
