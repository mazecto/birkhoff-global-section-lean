import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A local limit of pseudoholomorphic disks near a boundary point. Let `e` be a special spanning disk
and `K` a compact set of parameters in the closed unit disk not containing `z₀`. Let `u k` be embedded
`J̃`-holomorphic disks whose boundary loops `t ↦ e(c k t)` lie in `e(K)` and wind once around `e z₀`.
Let `z* = e^{2πi t₀}` and `r > 0`, and assume that on every compact subset of the closed disk within
distance `r` of `z*`, minus `z*`, `|∇(u k)|` is bounded at the points of the open disk uniformly in `k`.
Then a subsequence converges in `C^∞_loc` on that set, up to the unit circle, to a map `v` that is
smooth and nonvanishing there, `J̃`-holomorphic with finite energy in the open disk within distance `r`
of `z*`, and maps the unit circle within distance `r` of `z*`, minus `z*`, into `e(K)`. -/
theorem exists_subseq_tendstoCInftyLocWithin_near_boundary_point (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ r : ℝ) (hr : 0 < r)
    (hbd : ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → V 1,
      ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}) ∧
      (∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v ∧
      energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤ ∧
      (∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K) ∧
      TendstoCInftyLocWithin (fun k => u (φ k)) v (closedBall 0 1)
        ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀}) := by
  sorry

end FiniteEnergyPlane
