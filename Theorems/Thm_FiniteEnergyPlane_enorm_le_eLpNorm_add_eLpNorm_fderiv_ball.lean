import Theorems.Thm_JHolomorphic_enorm_sub_le_of_contDiffOn_ball
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Pointwise bound on the open unit disk by the `W^{1,p}` norm, `2 < p < ∞`. There is a constant
`C ≥ 0` such that every map `g : ℂ → E` of class `C¹` on the open unit disk `B` satisfies, at every
`z ∈ B`, `‖g z‖ ≤ C (‖g‖_{L^p(B)} + ‖Dg‖_{L^p(B)})`. -/
theorem enorm_le_eLpNorm_add_eLpNorm_fderiv_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
      ‖g z‖ₑ ≤ ENNReal.ofReal C * (eLpNorm g p (volume.restrict (ball 0 1)) +
        eLpNorm (fderiv ℝ g) p (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
