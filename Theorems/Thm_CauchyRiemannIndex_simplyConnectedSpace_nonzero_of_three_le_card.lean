import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace CauchyRiemannIndex

/-- If `ι` has at least three elements, the punctured space `ℝ^ι ∖ {0}` is simply connected. -/
theorem simplyConnectedSpace_nonzero_of_three_le_card {ι : Type*} [Fintype ι]
    (hι : 3 ≤ Fintype.card ι) : SimplyConnectedSpace {y : ι → ℝ // y ≠ 0} := by sorry

end CauchyRiemannIndex
