import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal NNReal

/-- A pointwise bound on a map and on its derivative over a measurable set of finite measure bounds its
`W^{1,p}` norm there: for every `B` there is `C` such that `‖u‖_{W^{1,p}(U)} ≤ C` for every `u` with
`‖u z‖ ≤ B` and `‖Du(z)‖ ≤ B` at all `z ∈ U`. -/
theorem sobolevNorm_one_le_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤) (B : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → E, (∀ z ∈ U, ‖u z‖ ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) →
      DbarRegularity.sobolevNorm 1 p U u ≤ C := by
  sorry

end FiniteEnergyPlane
