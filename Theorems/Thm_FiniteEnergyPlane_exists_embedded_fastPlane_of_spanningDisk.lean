import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Theorem 3.4, and Hryniewicz (2012), § 5.3, for a fixed strictly star-shaped level
`S = H⁻¹(1) ⊂ ℝ⁴` and a given special spanning disk. Let `P` be a prime periodic Reeb orbit with a special spanning
disk `e` (`IsSpecialSpanningDisk`) whose positive `dλ₀`-area is less than `C`, and suppose every periodic
Reeb orbit of period at most `C` is nondegenerate with Conley–Zehnder index at least `3`. Then for some
compatible complex structure `J` on `ξ` there is an embedded fast finite-energy `J̃`-holomorphic plane
asymptotic to `P` at `∞`. -/
theorem exists_embedded_fastPlane_of_spanningDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ ∃ u₀ : ℂ → V 1,
      IsFastPlane H J u₀ ∧ IsNondegenerateEnd H u₀ cylInf P 1 ∧ IsEmbeddedPlane u₀ := by
  sorry

end FiniteEnergyPlane
