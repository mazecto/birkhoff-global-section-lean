import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib

namespace FiniteEnergyPlane

/-- Winding numbers of a simple regular loop. Let `c : ℝ → ℂ` be a `1`-periodic loop of class `C²`
that is injective on `[0, 1)` and has nowhere vanishing derivative. If `c` winds once around some
point `z₀`, then its winding number around every point off the loop is `0` or `1`. -/
theorem hasLoopWind_sub_zero_or_one_of_injOn (c : ℝ → ℂ) (hc : ContDiff ℝ 2 c)
    (hper : Function.Periodic c 1) (hinj : Set.InjOn c (Set.Ico 0 1)) (h0 : ∀ t, deriv c t ≠ 0)
    (z₀ : ℂ) (hz₀ : HasLoopWind (fun t => c t - z₀) 1) (y : ℂ) (hy : ∀ t, c t ≠ y) :
    HasLoopWind (fun t => c t - y) 0 ∨ HasLoopWind (fun t => c t - y) 1 := by
  sorry

end FiniteEnergyPlane
