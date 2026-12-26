import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Finitely many singular points of a sequence of normalized disks. Let `e` be a special spanning disk,
`K` a compact set of parameters in the closed unit disk not containing `z₀`, and `q₁, q₂, q₃` three
distinct points of the unit circle. Let `u k` be embedded `J̃`-holomorphic disks whose boundary loops
`t ↦ e(c k t)` lie in `e(K)`, wind once around `e z₀`, and meet the characteristic leaves through
`q₁, q₂, q₃` at `c k 0, c k (1/4), c k (1/2)`. There are a subsequence, a number `γ > 0` and a finite set
`Γ` of the closed unit disk such that `|∇(u (φ j))|` is bounded, uniformly in `j`, at the points of the
open disk that lie in any compact subset of the closed disk minus `Γ`, and for every `z ∈ Γ` and
`δ > 0` the `dλ`-energy of `u (φ j)` on the open disk within distance `δ` of `z` eventually exceeds `γ`. -/
theorem exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ Γ : Finset ℂ,
      (↑Γ : Set ℂ) ⊆ closedBall 0 1 ∧
      (∀ Kc : Set ℂ, IsCompact Kc → Kc ⊆ closedBall 0 1 \ ↑Γ →
        ∃ M : ℝ, ∀ j, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u (φ j)) z ≤ M) ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball z δ) (u (φ j)) := by
  sorry

end FiniteEnergyPlane
