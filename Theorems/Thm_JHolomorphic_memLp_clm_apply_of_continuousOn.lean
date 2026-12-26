import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

section




namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- `L^p` on a compact set is preserved by applying a continuous operator family. -/
private theorem memLp_clm_apply_of_continuousOn_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set ℂ} (hK : IsCompact K) {p : ℝ≥0∞}
    {B : ℂ → X →L[ℝ] Y} (hB : ContinuousOn B K) {r : ℂ → X}
    (hr : MemLp r p (volume.restrict K)) : MemLp (fun z => B z (r z)) p (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hB
  have hBm : AEStronglyMeasurable B (volume.restrict K) :=
    hB.aestronglyMeasurable hK.measurableSet
  have hm : AEStronglyMeasurable (fun z => B z (r z)) (volume.restrict K) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hBm.prodMk hr.1)
  refine hr.of_le_mul (c := C) hm ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact (B z).le_of_opNorm_le (hC z hz) _

/-- A continuous map is in `L^p` on a compact set. -/
private theorem memLp_of_continuousOn_compact_aux {X : Type*} [NormedAddCommGroup X] {K : Set ℂ}
    (hK : IsCompact K) {p : ℝ≥0∞} {f : ℂ → X} (hf : ContinuousOn f K) :
    MemLp f p (volume.restrict K) := by
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hC z hz

end JHolomorphic

open JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

private theorem solution {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set ℂ} (hK : IsCompact K) {p : ℝ≥0∞}
    {B : ℂ → X →L[ℝ] Y} (hB : ContinuousOn B K) {r : ℂ → X}
    (hr : MemLp r p (volume.restrict K)) : MemLp (fun z => B z (r z)) p (volume.restrict K) :=
  memLp_clm_apply_of_continuousOn_aux hK hB hr

end

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- For a compact `K ⊆ ℂ`, an operator field `B` continuous on `K` and `r ∈ L^p(K)`, the map
`z ↦ B z (r z)` lies in `L^p(K)`. -/
theorem memLp_clm_apply_of_continuousOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set ℂ} (hK : IsCompact K) {p : ℝ≥0∞}
    {B : ℂ → X →L[ℝ] Y} (hB : ContinuousOn B K) {r : ℂ → X}
    (hr : MemLp r p (volume.restrict K)) : MemLp (fun z => B z (r z)) p (volume.restrict K) := by
  first
  | exact _root_.solution hK hB hr
  | (apply _root_.solution <;> assumption)

end JHolomorphic
