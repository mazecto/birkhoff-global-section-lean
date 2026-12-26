import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- Let `P` be a prime periodic orbit such that no positive power of its linearized return map on `ξ` has a
nonzero fixed vector. Then every periodic orbit `R` starting on the image of `P`, at any point and with any
period, is non-degenerate. -/
theorem linearizedXiPath_eq_zero_of_mulVec_eq (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (hnd : ∀ n : ℕ, 0 < n → ∀ v : Fin 2 → ℝ,
      (linearizedXiPath H P Y 1 ^ n).mulVec v = v → v = 0)
    (R : PeriodicOrbit H) (hR : R.x 0 ∈ P.image) (Y' : ℝ → (R4 →L[ℝ] R4))
    (hY' : IsLinearizedFlow H R.x Y') (v : Fin 2 → ℝ)
    (hv : (linearizedXiPath H R Y' 1).mulVec v = v) : v = 0 := by sorry

end HryniewiczCriterion
