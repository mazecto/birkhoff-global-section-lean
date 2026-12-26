import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem eqOn_closedBall_of_ae_eq_diskMeasure_aux {E : Type*} [NormedAddCommGroup E] (f g : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (h : f =ᵐ[diskMeasure] g) : Set.EqOn f g (closedBall 0 1) := by
  have h1 : Set.EqOn f g (ball 0 1) :=
    Measure.eqOn_of_ae_eq h (hf.mono ball_subset_closedBall) (hg.mono ball_subset_closedBall)
      (by rw [isOpen_ball.interior_eq]; exact subset_closure)
  exact h1.of_subset_closure hf hg ball_subset_closedBall
    (by rw [closure_ball (0 : ℂ) one_ne_zero])

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution {E : Type*} [NormedAddCommGroup E] (f g : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (h : f =ᵐ[diskMeasure] g) : Set.EqOn f g (closedBall 0 1) :=
  eqOn_closedBall_of_ae_eq_diskMeasure_aux f g hf hg h

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Two maps continuous on the closed unit disk `D̄` that agree almost everywhere on the open
unit disk agree everywhere on `D̄`. -/
theorem eqOn_closedBall_of_ae_eq_diskMeasure {E : Type*} [NormedAddCommGroup E] (f g : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (h : f =ᵐ[diskMeasure] g) : Set.EqOn f g (closedBall 0 1) := by
  first
  | exact _root_.solution f g hf hg h
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
