import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric

/-- Let `U ⊆ ℂ` be convex and let `G : ℂ → ℂ` be continuous and nonvanishing on `U \ {z₀}`. If the
circle of radius `τ > 0` about `z₀` lies in `U` and `G` has winding number `k` along it, then `G` has
winding number `k` along every loop `c` in `U` that winds once around `z₀`. -/
theorem hasLoopWind_comp_of_hasLoopWind_ccwLoop (G : ℂ → ℂ) (U : Set ℂ) (hU : Convex ℝ U)
    (z₀ : ℂ) (τ : ℝ) (hτ : 0 < τ) (hτU : sphere z₀ τ ⊆ U)
    (hG : ContinuousOn G (U \ {z₀})) (hG0 : ∀ z ∈ U, z ≠ z₀ → G z ≠ 0) {k : ℤ}
    (hk : HasLoopWind (fun t => G (z₀ + ccwLoop τ t)) k) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ U)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    HasLoopWind (fun t => G (c t)) k := by
  sorry

end FiniteEnergyPlane
