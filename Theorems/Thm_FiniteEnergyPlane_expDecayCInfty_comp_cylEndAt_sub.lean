import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff Real

/-- Let `g` be smooth on a ball around `w`. In the cylindrical coordinates `z = w + e^{-2π(s+it)}` the
difference `g(z) - g(w)` decays like `e^{-2πs}` in `C^∞`. -/
theorem expDecayCInfty_comp_cylEndAt_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (w : ℂ) (r : ℝ) (hr : 0 < r) (hg : ContDiffOn ℝ ∞ g (ball w r)) :
    ExpDecayCInfty (fun p : ℝ × ℝ => g (cylEndAt w p.1 p.2) - g w) (2 * π) := by
  sorry

end FiniteEnergyPlane
