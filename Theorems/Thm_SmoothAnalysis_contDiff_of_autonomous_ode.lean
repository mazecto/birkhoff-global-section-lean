import Mathlib

open scoped ContDiff

namespace SmoothAnalysis

/-- A solution of `s' = V(s)` defined for all times is smooth if `V` is smooth at every point of the solution. -/
theorem contDiff_of_autonomous_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E} {s : ℝ → E}
    (hs : ∀ t, HasDerivAt s (V (s t)) t) (hV : ∀ t, ContDiffAt ℝ ∞ V (s t)) : ContDiff ℝ ∞ s := by sorry

end SmoothAnalysis
