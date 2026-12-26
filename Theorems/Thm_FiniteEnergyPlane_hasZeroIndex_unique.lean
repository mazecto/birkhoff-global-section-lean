import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The local index of an isolated zero of a function `ℂ → ℂ` is unique. -/
theorem hasZeroIndex_unique {f : ℂ → ℂ} {z₀ : ℂ} {k m : ℤ} (hk : HasZeroIndex f z₀ k)
    (hm : HasZeroIndex f z₀ m) : k = m := by
  sorry

end FiniteEnergyPlane
