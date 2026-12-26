import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The divergence of the characteristic field of a smooth disk `e : ℂ → V 1` is the `dλ₀`-area
density of `e`: `(DV · 1).re + (DV · i).im = ω₀(∂ₛe, ∂ₜe)` for `V = charField e`. -/
theorem charField_div_eq_omega0 (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z : ℂ) :
    (fderiv ℝ (charField e) z 1).re + (fderiv ℝ (charField e) z Complex.I).im =
      omega0 (ds e z) (dt e z) := by
  sorry

end FiniteEnergyPlane
