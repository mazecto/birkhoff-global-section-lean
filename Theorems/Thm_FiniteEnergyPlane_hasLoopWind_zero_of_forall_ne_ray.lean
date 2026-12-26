import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- A continuous `1`-periodic loop in `ℂ` that misses a closed ray `{s w : s ≥ 0}` (`w ≠ 0`)
has winding number `0`. -/
theorem hasLoopWind_zero_of_forall_ne_ray (q : ℝ → ℂ) (hq : Continuous q)
    (hper : Function.Periodic q 1) (w : ℂ) (hw : w ≠ 0)
    (h : ∀ t, ∀ s : ℝ, 0 ≤ s → q t ≠ s * w) : HasLoopWind q 0 := by
  sorry

end FiniteEnergyPlane
