import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 36; Hryniewicz (2014), § 3.2, for one complex structure. Let `e` be a
special spanning disk for `P` with singular point `e z₀` and positive area less than `C`, and let `U` be a
neighbourhood of `z₀`. There are a special spanning disk `e'` with the same singular point, equal to `e` off `U`
and of positive area less than `C`, a compatible `J₀`, and an embedded `J̃₀`-holomorphic disk with boundary on
`e'`, winding once around the singular point, whose projection to `S` is disjoint from `x(ℝ)`. -/
theorem exists_spanningDisk_embeddedHoloDisk_near_elliptic (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
        ∃ u₀ : ℂ → V 1, IsEmbeddedHoloDisk H J₀ e' z₀ (ball 0 1) u₀ ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x := by
  sorry

end FiniteEnergyPlane
