import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff Real

/-- Exponential `C^∞` decay on a cylindrical end is preserved under composition on the left with a
map that is smooth near `0` and vanishes at `0`: if `a` decays like `e^{-bs}` (`b > 0`) and `G` is
smooth on `ball 0 r` with `G 0 = 0`, then `G ∘ a` decays like `e^{-bs}`. -/
theorem expDecayCInfty_comp_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (r : ℝ) (hr : 0 < r) (hG : ContDiffOn ℝ ∞ G (ball 0 r)) (hG0 : G 0 = 0)
    (a : ℝ × ℝ → E) (b : ℝ) (hb : 0 < b) (ha : ExpDecayCInfty a b) :
    ExpDecayCInfty (fun p => G (a p)) b := by
  sorry

end FiniteEnergyPlane
