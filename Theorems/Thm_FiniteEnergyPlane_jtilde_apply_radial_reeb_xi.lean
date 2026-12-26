import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The values of `J̃` on the symplectization frame. For `y ≠ 0`, with `x = proj H y` and
`r = scaleToS H y`, `J̃(y)` maps the radial vector `∂ₐ = 2y` to the lifted Reeb vector
`r⁻¹ R(x)`, maps `r⁻¹ R(x)` to `-2y`, and agrees with `J(x)` on `ξ_x`. -/
theorem jtilde_apply_radial_reeb_xi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0) :
    Jtilde H J y ((2 : ℝ) • y) = (scaleToS H y)⁻¹ • reeb H (proj H y) ∧
      Jtilde H J y ((scaleToS H y)⁻¹ • reeb H (proj H y)) = -((2 : ℝ) • y) ∧
      ∀ v : V 1, IsInXi H (proj H y) v → Jtilde H J y v = J (proj H y) v := by
  sorry

end FiniteEnergyPlane
