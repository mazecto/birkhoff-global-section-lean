import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem memLp_four_diskMeasure_of_continuousOn_aux {E : Type*} [NormedAddCommGroup E] (f : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) : MemLp f 4 diskMeasure := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  haveI : IsFiniteMeasure diskMeasure := ⟨by simp [diskMeasure, measure_ball_lt_top]⟩
  refine MemLp.of_bound ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    M ?_
  rw [ae_restrict_iff' measurableSet_ball]
  exact ae_of_all _ (fun z hz => hM z (ball_subset_closedBall hz))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution {E : Type*} [NormedAddCommGroup E] (f : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) : MemLp f 4 diskMeasure :=
  memLp_four_diskMeasure_of_continuousOn_aux f hf

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A map continuous on the closed unit disk `D̄` is in `L⁴` of the open unit disk: `f ∈ L⁴(D)`
(with Lebesgue measure on `D`). -/
theorem memLp_four_diskMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E] (f : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) : MemLp f 4 diskMeasure := by
  first
  | exact _root_.solution f hf
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
