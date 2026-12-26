import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Topology

/-- Let `S = H⁻¹(1)` be a strictly star-shaped level. The global-frame coordinate map
`(x, v) ↦ xiCoordC H x v` is jointly continuous at every point `(x, v)` with `x ∈ S`. -/
theorem continuousAt_xiCoordC_prod (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x v : V 1}
    (hx : H x = 1) : ContinuousAt (fun p : V 1 × V 1 => xiCoordC H p.1 p.2) (x, v) := by
  sorry

end FiniteEnergyPlane
