import Definitions.Def_FiniteEnergyPlane_Winding

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- For an even function `H` on `ℝ⁴`, the coordinates of `-v` at `-x` in the global frame of the contact planes equal those of `v` at `x`. -/
theorem xiCoordC_neg_of_even (H : V 1 → ℝ) (he : ∀ x, H (-x) = H x) (x v : V 1) :
    xiCoordC H (-x) (-v) = xiCoordC H x v := by
  sorry

end FiniteEnergyPlane
