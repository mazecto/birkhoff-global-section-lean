import Definitions.Def_CauchyRiemannIndex_Setting

namespace FiniteEnergyPlane

open MeasureTheory CauchyRiemannIndex

/-- A strongly measurable `f` on the strip with `‖f (s, t)‖ ≤ C e^{-κ|s|}`, `κ > 0`, lies in
`L⁴(cylMeasure)`. -/
theorem memLp_four_of_exp_bound {E : Type*} [NormedAddCommGroup E] (f : ℝ × ℝ → E)
    (hf : AEStronglyMeasurable f cylMeasure) (C κ : ℝ) (hκ : 0 < κ)
    (hb : ∀ s t, ‖f (s, t)‖ ≤ C * Real.exp (-(κ * |s|))) : MemLp f 4 cylMeasure := by
  sorry

end FiniteEnergyPlane
