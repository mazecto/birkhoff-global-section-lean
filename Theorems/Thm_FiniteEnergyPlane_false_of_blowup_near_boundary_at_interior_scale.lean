import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `e` be a special spanning disk, `K` a compact set of parameters in the closed unit disk not
containing `z₀`, and `q₁, q₂, q₃` three distinct points of the unit circle. Let `u k` be embedded
`J̃`-holomorphic disks whose boundary loops `t ↦ e(c k t)` lie in `e(K)`, wind once around `e z₀`, and meet
the characteristic leaves through `q₁, q₂, q₃` at `1, i, -1`. There are no points `ζ k` of the closed unit
disk with `|ζ k| → 1` and numbers `R k`, `ε k > 0` with `ε k → 0`, `ε k * R k → ∞`, `|∇(u k)| ≤ 2 R k` on the
open disk within distance `ε k` of `ζ k`, `|∇(u k)(p k)| ≥ R k / 2` at interior points `p k` with
`|p k - ζ k| * R k ≤ 1`, and `(1 - |ζ k|) * R k → ∞`. -/
theorem false_of_blowup_near_boundary_at_interior_scale (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃)
    (ζ : ℕ → ℂ) (hζ : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1)
    (hζ1 : Tendsto (fun k => ‖ζ k‖) atTop (𝓝 1)) (R ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεR : Tendsto (fun k => ε k * R k) atTop atTop)
    (hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm H (u k) y ≤ 2 * R k)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1)
    (hpR : ∀ k, R k ≤ 2 * gradNorm H (u k) (p k))
    (hint : Tendsto (fun k => (1 - ‖ζ k‖) * R k) atTop atTop) : False := by
  sorry

end FiniteEnergyPlane
