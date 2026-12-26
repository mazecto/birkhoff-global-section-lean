import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- A continuous `1`-periodic loop in `ℂ \ {0}` has a winding number. -/
theorem exists_hasLoopWind (f : ℝ → ℂ) (hf : Continuous f) (hper : Function.Periodic f 1)
    (h0 : ∀ t, f t ≠ 0) : ∃ k : ℤ, HasLoopWind f k := by
  sorry

end FiniteEnergyPlane
