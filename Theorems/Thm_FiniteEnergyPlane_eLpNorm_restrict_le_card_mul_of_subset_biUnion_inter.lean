import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Finite-cover bound for the restricted `L^q` seminorm on a subset of `H ⊆ ℂ`, `1 ≤ q`. If
`S ⊆ H` (measurable) is covered by the balls `B(x, s)`, `x ∈ t` (a finite set), and
`‖f‖_{L^q(B(x,s) ∩ H)} ≤ C` for every `x ∈ t`, then `‖f‖_{L^q(S)} ≤ #t · C`. -/
theorem eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter {F : Type*}
    [NormedAddCommGroup F] {f : ℂ → F} (hf : AEStronglyMeasurable f volume) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (H S : Set ℂ) (hH : MeasurableSet H) (hS : MeasurableSet S) (hSH : S ⊆ H)
    (t : Finset ℂ) (s : ℝ) (hcov : S ⊆ ⋃ x ∈ t, ball x s) (C : ℝ≥0∞)
    (h : ∀ x ∈ t, eLpNorm f q (volume.restrict (ball x s ∩ H)) ≤ C) :
    eLpNorm f q (volume.restrict S) ≤ t.card * C := by
  sorry

end FiniteEnergyPlane
