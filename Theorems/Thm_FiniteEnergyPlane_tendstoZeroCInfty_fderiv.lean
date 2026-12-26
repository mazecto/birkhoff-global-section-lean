import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

/-- If `f → 0` in `C^∞` on the end, then so does its derivative `Df`. -/
theorem tendstoZeroCInfty_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : TendstoZeroCInfty f) : TendstoZeroCInfty (fderiv ℝ f) := by
  sorry

end FiniteEnergyPlane
