import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Set

/-- A locally injective loop on the unit circle with winding number `1` is injective on one period:
if `γ` is a `1`-periodic loop with `‖γ t‖ = 1` and winding number `1`, and every point has a
neighbourhood on which `γ` is injective, then `γ` is injective on `[0, 1)`. -/
theorem injOn_Ico_of_hasLoopWind_one (γ : ℝ → ℂ) (hγ : HasLoopWind γ 1) (h1 : ∀ t, ‖γ t‖ = 1)
    (hloc : ∀ t, ∃ ε > 0, InjOn γ (ball t ε)) : InjOn γ (Ico 0 1) := by
  sorry

end FiniteEnergyPlane
