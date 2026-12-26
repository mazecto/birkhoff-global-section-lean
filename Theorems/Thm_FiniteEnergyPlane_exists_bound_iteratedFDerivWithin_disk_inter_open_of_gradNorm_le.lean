import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform `C^m` bounds, up to the unit circle, for `J̃`-holomorphic maps with boundary on `e(K)` and bounded
gradients on part of the disk. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with
no zero of the characteristic field of `e`. Let `D` be the closed unit disk and `U ⊆ ℂ` open. Let `u k` be `C^∞` on
`D ∩ U`, `J̃`-holomorphic on `D̊ ∩ U`, with the points of the unit circle in `U` mapped into `e(K)`. Assume that
every compact subset of `D ∩ U` is mapped by all `u k` into one compact set not containing `0`, and that on it
`|∇(u k)|` is bounded at the points of the open disk, uniformly in `k`. Then on every compact subset of `D ∩ U`,
each derivative of `u k` within `D` is bounded uniformly in all sufficiently large `k`. -/
theorem exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1 ∩ U))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ U) (u k))
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1 ∩ U, u k z ∈ e '' K)
    (himg : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U →
      ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K')
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∀ z ∈ Q, ‖iteratedFDerivWithin ℝ m (u k) (closedBall 0 1) z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
