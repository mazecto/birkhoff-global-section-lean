import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FiniteEnergyPlane

open Metric

/-- Every distance `t ∈ [0, 2]` from the boundary point `1` is attained on the unit circle: there
is `w` with `|w| = 1` and `|w - 1| = t`. -/
theorem exists_mem_sphere_norm_sub_one_eq (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ w ∈ sphere (0 : ℂ) 1, ‖w - 1‖ = t := by
  sorry

end FiniteEnergyPlane
