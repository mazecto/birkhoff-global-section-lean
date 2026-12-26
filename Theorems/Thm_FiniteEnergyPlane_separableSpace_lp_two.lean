import Mathlib

namespace FiniteEnergyPlane

/-- The real Hilbert sequence space `ℓ²(I)` over a countable index set `I` is separable. -/
theorem separableSpace_lp_two (I : Type) [Countable I] :
    TopologicalSpace.SeparableSpace (lp (fun _ : I => ℝ) 2) := by
  sorry

end FiniteEnergyPlane
