import Mathlib.Analysis.Calculus.ContDiff.Basic
import Definitions.Def_HryniewiczCriterion_Basic

namespace HryniewiczCriterion

open scoped ContDiff

/-- Every trajectory of the Hamiltonian vector field of a smooth function on `ℝ⁴` is smooth in time. -/
theorem contDiff_of_isTrajectory {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) {x : ℝ → R4}
    (hx : IsTrajectory H x) : ContDiff ℝ ∞ x := by sorry

end HryniewiczCriterion
