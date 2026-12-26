import Mathlib

open Filter Topology Set
open scoped ContDiff

namespace IsLocalMin

/-- The second derivative of a `C²` function at a local minimum is positive semidefinite. -/
theorem fderiv_fderiv_apply_self_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {y : E} (hg : ContDiff ℝ 2 g) (hmin : IsLocalMin g y) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ g) y v v := by sorry

end IsLocalMin
