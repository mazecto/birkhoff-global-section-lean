import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Definitions.Def_HryniewiczCriterion_Basic

namespace HryniewiczCriterion

/-- If `λ₀(y, v) > 0` and `a > 0`, then `y`, `v` and `a Q₂ y + b y` are linearly independent, where `Q₂` is the
quaternionic matrix used in the global frame of the contact structure. -/
theorem linearIndependent_of_liouvilleForm_pos {y v : R4} (h : 0 < liouvilleForm y v) {a b : ℝ} (ha : 0 < a) :
    LinearIndependent ℝ ![y, v, a • quatQ2 y + b • y] := by sorry

end HryniewiczCriterion
