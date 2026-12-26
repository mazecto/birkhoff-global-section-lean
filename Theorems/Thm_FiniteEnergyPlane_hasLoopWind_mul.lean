import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Winding numbers add under pointwise multiplication of loops in `ℂ \ {0}`. -/
theorem hasLoopWind_mul {f g : ℝ → ℂ} {k m : ℤ} (hf : HasLoopWind f k)
    (hg : HasLoopWind g m) : HasLoopWind (fun t => f t * g t) (k + m) := by
  sorry

end FiniteEnergyPlane
