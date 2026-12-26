import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Let `e` embed the disk of radius `ρ > 1` into `S` with
exactly one characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk with boundary loop in `e(D)`, winding once around `e z₀`. For every open set `W`
containing `u₀(D̄)` there are `k` and `ε > 0` such that for every compatible `J` that is `ε`-close to `J₀` in
`C^k` there is an embedded `J̃`-holomorphic disk with boundary loop in `e(D)`, winding once around `e z₀`,
which maps the closed unit disk into `W`. -/
theorem exists_embeddedHoloDisk_of_isXiClose (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (W : Set (V 1)) (hW : IsOpen W)
    (hu₀W : u₀ '' closedBall 0 1 ⊆ W) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ u : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u ∧ u '' closedBall 0 1 ⊆ W := by
  sorry

end FiniteEnergyPlane
