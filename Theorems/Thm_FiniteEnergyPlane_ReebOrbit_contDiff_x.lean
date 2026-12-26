import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The parametrization `x` of a periodic Reeb orbit on a strictly star-shaped level is `C^∞`. -/
theorem ReebOrbit.contDiff_x {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) : ContDiff ℝ ∞ P.x := by
  sorry

end FiniteEnergyPlane
