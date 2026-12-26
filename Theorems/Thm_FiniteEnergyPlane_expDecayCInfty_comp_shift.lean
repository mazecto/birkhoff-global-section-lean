import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff Real

/-- Exponential `C^∞` decay on a cylindrical end is preserved under composition on the right with a
map exponentially close to a translation: if `f` decays like `e^{-b's}` (any real `b'`) and `E`
decays like `e^{-bs}` with `b > 0`, then `p ↦ f (p + c + E p)` decays like `e^{-b's}`. -/
theorem expDecayCInfty_comp_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (b' : ℝ) (hf : ExpDecayCInfty f b')
    (E : ℝ × ℝ → ℝ × ℝ) (b : ℝ) (hb : 0 < b) (hE : ExpDecayCInfty E b) (c : ℝ × ℝ) :
    ExpDecayCInfty (fun p => f (p + c + E p)) b' := by
  sorry

end FiniteEnergyPlane
