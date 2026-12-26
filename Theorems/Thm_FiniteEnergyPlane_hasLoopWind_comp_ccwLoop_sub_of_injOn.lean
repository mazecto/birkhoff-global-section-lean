import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric

/-- Circles around the centre of an orientation-preserving injective chart wind once. Let
`φ : ℂ → ℂ` be `C¹`, injective on the disk of radius `r`, with positive Jacobian at `0`. Then for
every `0 < τ < r` the loop `t ↦ φ(τ e^{2πit}) - φ(0)` has winding number `1`. -/
theorem hasLoopWind_comp_ccwLoop_sub_of_injOn (φ : ℂ → ℂ) (r : ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφi : Set.InjOn φ (ball 0 r))
    (hφd : 0 < LinearMap.det (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ)) (τ : ℝ) (hτ : 0 < τ) (hτr : τ < r) :
    HasLoopWind (fun t => φ (ccwLoop τ t) - φ 0) 1 := by
  sorry

end FiniteEnergyPlane
