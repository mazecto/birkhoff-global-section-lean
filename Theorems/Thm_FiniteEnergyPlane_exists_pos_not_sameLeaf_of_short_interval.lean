import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Short boundary arcs of normalized disks miss a fixed fraction of the leaves. Let `e` be a special
spanning disk, `K` a compact set of parameters in the closed unit disk not containing `z₀`, and
`q₁, q₂, q₃` three distinct points of the unit circle. There is `δ > 0` such that for every embedded
`J̃`-holomorphic disk `u` whose boundary loop `t ↦ e(c t)` lies in `e(K)`, winds once around `e z₀` and
meets the characteristic leaves through `q₁, q₂, q₃` at `c 0, c (1/4), c (1/2)`, and for all `t₀, θ`,
some circle point `e^{2πi(θ + s)}` with `0 ≤ s ≤ 1 - δ` lies on no leaf through a point `c t` with
`|t - t₀| < δ`. -/
theorem exists_pos_not_sameLeaf_of_short_interval (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃) :
    ∃ δ > 0, ∀ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ K u →
      HasDiskBoundary e z₀ K u c → SameLeaf e (c 0) q₁ → SameLeaf e (c (1 / 4)) q₂ →
      SameLeaf e (c (1 / 2)) q₃ → ∀ t₀ θ : ℝ, ∃ s ∈ Icc (0 : ℝ) (1 - δ),
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ¬ SameLeaf e (c t) (ccwLoop 1 (θ + s)) := by
  sorry

end FiniteEnergyPlane
