import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- On a fast finite-energy plane, the `ξ`-component `π ∂ₛw` of the derivative of
`w = proj ∘ u` vanishes nowhere. -/
theorem piDs_ne_zero_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hfast : IsFastPlane H J u) (z : ℂ) : piDs H u z ≠ 0 := by
  sorry

end FiniteEnergyPlane
