import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Proposition 3.2 (i), (iii), (v); Hryniewicz (2014), § 3.2.
Let `e` be a special spanning disk for the prime orbit `P`, and let `u₀` be an embedded `J̃`-holomorphic disk with
boundary loop in `e` of the open unit disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`. Then there are a compact set `K` in the closed unit disk with
`z₀ ∉ K` and a sequence of embedded `J̃`-holomorphic disks `u n`, with boundary loops in `e` of the open disk and
in `e(K)`, winding once around `e z₀`, disjoint from `ℝ × x(ℝ)`, whose boundary points at `1, i, -1` lie on the
characteristic leaves through `1, i, -1`, such that no subsequence converges in `C^∞` on the closed disk to an
embedded `J̃`-holomorphic disk with boundary loop in `e` of the closed disk winding once around `e z₀`. -/
theorem exists_seq_embeddedHoloDisk_noncompact_normalized (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u₀)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ closedBall 0 1 ∧ z₀ ∉ K ∧
      ∃ (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ),
        (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n)) ∧
        (∀ n, HasDiskBoundary e z₀ K (u n) (c n)) ∧
        (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x) ∧
        (∀ n, SameLeaf e (c n 0) 1 ∧ SameLeaf e (c n (1 / 4)) Complex.I ∧
          SameLeaf e (c n (1 / 2)) (-1)) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ℂ → V 1,
          IsEmbeddedHoloDisk H J e z₀ (closedBall 0 1) v →
          ¬ TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) ∅ := by
  sorry

end FiniteEnergyPlane
