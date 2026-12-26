import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `w : ℂ → ℂ` be smooth on the closed unit disk, holomorphic on the open disk
(`∂ₛw + i ∂ₜw = 0`), with boundary values tangent to the circle: `w(e^{2πit}) ∈ ℝ · i e^{2πit}` for
all `t`. Then `w` is, on the closed disk, a real linear combination of `1 - z²`, `i (1 + z²)` and `i z`. -/
theorem exists_eq_infinitesimalMobius_of_dbar_eq_zero (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (hdbar : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z = 0)
    (hb : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t)) :
    ∃ a : Fin 3 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, w z = a 0 • (1 - z ^ 2) +
      a 1 • (Complex.I * (1 + z ^ 2)) + a 2 • (Complex.I * z) := by
  sorry

end FiniteEnergyPlane
