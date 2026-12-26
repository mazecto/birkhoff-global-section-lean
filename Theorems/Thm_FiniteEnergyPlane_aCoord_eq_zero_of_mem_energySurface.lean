import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- On a strictly star-shaped level `S = H⁻¹(1)` the `ℝ`-coordinate of the symplectization vanishes:
`aCoord H x = 0` for every `x` with `H x = 1`. -/
theorem aCoord_eq_zero_of_mem_energySurface {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : H x = 1) : aCoord H x = 0 := by
  sorry

end FiniteEnergyPlane
