import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric

/-- Let `h` have nonzero winding number along the circle of radius `R` about `c`, and let `g` be
continuous on the closed disc with `‖g - h‖ < ‖h‖` on that circle. Then `g` has a zero in the
closed disc. -/
theorem exists_eq_zero_of_hasLoopWind_of_norm_sub_lt (g h : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hg : ContinuousOn g (closedBall c R)) (k : ℤ) (hk : k ≠ 0)
    (hw : HasLoopWind (fun t => h (c + ccwLoop R t)) k)
    (hclose : ∀ t : ℝ, ‖g (c + ccwLoop R t) - h (c + ccwLoop R t)‖ < ‖h (c + ccwLoop R t)‖) :
    ∃ z ∈ closedBall c R, g z = 0 := by
  sorry

end FiniteEnergyPlane
