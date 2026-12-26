import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace DbarRegularity

/-- Distance between the radial projections to the unit sphere: for `v ≠ 0`,
`|u/|u| - v/|v|| ≤ 2 |u - v| / |v|` (with `0/|0| = 0`). -/
theorem norm_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖v‖ := by sorry

end DbarRegularity
