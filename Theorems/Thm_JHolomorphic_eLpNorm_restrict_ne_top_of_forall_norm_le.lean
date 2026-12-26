import Definitions.Def_JHolomorphic_Setting

section




namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

private theorem eLpNorm_restrict_ne_top_of_forall_norm_le_aux {F : Type*} [NormedAddCommGroup F]
    {f : ℂ → F} {K : Set ℂ} (hK : IsCompact K) (q : ℝ≥0∞) {B : ℝ}
    (hB : ∀ x ∈ K, ‖f x‖ ≤ B) : eLpNorm f q (volume.restrict K) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (eLpNorm_le_of_ae_bound (C := B) ?_) ?_)
  · exact (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hB)
  · rw [Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      hK.measure_lt_top.ne) ENNReal.ofReal_lt_top

end JHolomorphic

open JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

private theorem solution {F : Type*} [NormedAddCommGroup F]
    {f : ℂ → F} {K : Set ℂ} (hK : IsCompact K) (q : ℝ≥0∞) {B : ℝ}
    (hB : ∀ x ∈ K, ‖f x‖ ≤ B) : eLpNorm f q (volume.restrict K) ≠ ⊤ :=
  eLpNorm_restrict_ne_top_of_forall_norm_le_aux hK q hB

end

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- A function bounded on a compact set `K ⊆ ℂ` has finite `L^q` norm on `K`. -/
theorem eLpNorm_restrict_ne_top_of_forall_norm_le {F : Type*} [NormedAddCommGroup F]
    {f : ℂ → F} {K : Set ℂ} (hK : IsCompact K) (q : ℝ≥0∞) {B : ℝ}
    (hB : ∀ x ∈ K, ‖f x‖ ≤ B) : eLpNorm f q (volume.restrict K) ≠ ⊤ := by
  first
  | exact _root_.solution hK q hB
  | (apply _root_.solution <;> assumption)

end JHolomorphic
