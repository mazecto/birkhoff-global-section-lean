import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff Real

/-- Decay is preserved by composition with a map asymptotic to `z ↦ κ z`. If `χ(z)/z - κ`
decays like `e^{-bs}` in `C^∞` in the cylindrical coordinates `z = e^{2π(s+it)}` (`κ ≠ 0`,
`b > 0`) and `f(z)` decays like `e^{-b's}` in `C^∞`, then so does `f(χ(z))`. -/
theorem expDecayCInfty_comp_of_div_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : ℂ → ℂ) (κ : ℂ) (hκ : κ ≠ 0) (b : ℝ) (hb : 0 < b)
    (has : ExpDecayCInfty (fun p : ℝ × ℝ => χ (cylInf p.1 p.2) / cylInf p.1 p.2 - κ) b)
    (f : ℂ → F) (b' : ℝ) (hf : ExpDecayCInfty (fun p : ℝ × ℝ => f (cylInf p.1 p.2)) b') :
    ExpDecayCInfty (fun p : ℝ × ℝ => f (χ (cylInf p.1 p.2))) b' := by
  sorry

end FiniteEnergyPlane
