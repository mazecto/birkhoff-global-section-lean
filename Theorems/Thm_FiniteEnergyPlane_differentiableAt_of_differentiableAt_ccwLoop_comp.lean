import Mathlib
import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- An angle function that is continuous at `t` is differentiable at `t` as soon as the point it
describes on the unit circle is: if `L : ℝ → ℝ` is continuous at `t` and `s ↦ e^{2πi L(s)}` is
differentiable at `t`, then `L` is differentiable at `t`. -/
theorem differentiableAt_of_differentiableAt_ccwLoop_comp {L : ℝ → ℝ} {t : ℝ}
    (hL : ContinuousAt L t) (hd : DifferentiableAt ℝ (fun s => ccwLoop 1 (L s)) t) :
    DifferentiableAt ℝ L t := by
  sorry

end FiniteEnergyPlane
