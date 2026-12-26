import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- For `x ∈ S = H⁻¹(1)` and `a, b ∈ ξ_x`, the global-frame coordinates `ψ_x = xiCoordC H x` satisfy
`Im(conj ψ_x(a) · ψ_x(b)) = ω₀(a, b)`. -/
theorem im_conj_xiCoordC_mul (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : H x = 1) {a b : V 1} (ha : IsInXi H x a) (hb : IsInXi H x b) :
    (starRingEnd ℂ (xiCoordC H x a) * xiCoordC H x b).im = omega0 a b := by
  sorry

end FiniteEnergyPlane
