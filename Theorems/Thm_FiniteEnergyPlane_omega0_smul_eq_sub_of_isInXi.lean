import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The contact plane `ξ_x` of a strictly star-shaped level in `ℝ⁴` is a symplectic plane: any three
vectors `u, v, w ∈ ξ_x` satisfy `ω₀(u, w) v = ω₀(v, w) u - ω₀(v, u) w`. -/
theorem omega0_smul_eq_sub_of_isInXi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) {u v w : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v)
    (hw : IsInXi H x w) :
    omega0 u w • v = omega0 v w • u - omega0 v u • w := by
  sorry

end FiniteEnergyPlane
