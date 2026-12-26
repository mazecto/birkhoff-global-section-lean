import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- A loop in `ℂ \ {0}` whose imaginary part has derivative `c` times its real part, for a
constant `c > 0`, has nonnegative winding number. -/
theorem hasLoopWind_nonneg_of_hasDerivAt_im {g : ℝ → ℂ} {k : ℤ} {c : ℝ}
    (hg : HasLoopWind g k) (hc : 0 < c)
    (hd : ∀ t, HasDerivAt (fun s => (g s).im) (c * (g t).re) t) : 0 ≤ k := by
  sorry

end FiniteEnergyPlane
