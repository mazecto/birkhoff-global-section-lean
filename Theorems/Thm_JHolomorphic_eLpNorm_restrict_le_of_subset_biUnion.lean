import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- If a measurable set `K ⊆ ℂ` is covered by the discs `B(x, r)`, `x ∈ t`, for a finite set
`t`, and `‖f‖_{L^q(B(x,r))} ≤ C` for every `x ∈ t` (`q ≥ 1`), then `‖f‖_{L^q(K)} ≤ #t · C`. -/
theorem eLpNorm_restrict_le_of_subset_biUnion {F : Type*} [NormedAddCommGroup F]
    {f : ℂ → F} (hf : AEStronglyMeasurable f volume) {q : ℝ≥0∞} (hq : 1 ≤ q) (K : Set ℂ)
    (hKm : MeasurableSet K) (t : Finset ℂ) (r : ℝ) (hK : K ⊆ ⋃ x ∈ t, ball x r) (C : ℝ≥0∞)
    (h : ∀ x ∈ t, eLpNorm f q (volume.restrict (ball x r)) ≤ C) :
    eLpNorm f q (volume.restrict K) ≤ t.card * C := by
  sorry

end JHolomorphic
