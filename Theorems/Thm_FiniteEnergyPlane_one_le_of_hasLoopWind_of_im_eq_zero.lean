import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- A loop in `ℂ \ {0}` whose imaginary part has derivative `c` times its real part, for a
constant `c > 0`, and which is real at some time `t₀`, has winding number at least `1`. -/
theorem one_le_of_hasLoopWind_of_im_eq_zero {g : ℝ → ℂ} {k : ℤ} {c : ℝ}
    (hg : HasLoopWind g k) (hc : 0 < c)
    (hd : ∀ t, HasDerivAt (fun s => (g s).im) (c * (g t).re) t) {t₀ : ℝ}
    (ht₀ : (g t₀).im = 0) : 1 ≤ k := by
  sorry

end FiniteEnergyPlane
