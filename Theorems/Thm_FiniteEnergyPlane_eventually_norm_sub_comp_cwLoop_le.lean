import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `F` is continuous on the punctured disc `B(z₀, R) \ {z₀}` and `0 < r₀ < R`, then the loops
`t ↦ F(z₀ + r e^{-2π i t})` converge uniformly in `t ∈ ℝ` to the loop of radius `r₀` as `r → r₀`. -/
theorem eventually_norm_sub_comp_cwLoop_le {E : Type*} [NormedAddCommGroup E] (F : ℂ → E)
    (z₀ : ℂ) (R : ℝ) (hF : ContinuousOn F (ball z₀ R \ {z₀})) (r₀ : ℝ) (hr₀ : r₀ ∈ Set.Ioo 0 R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 r₀, ∀ t : ℝ, ‖F (cwLoop z₀ r t) - F (cwLoop z₀ r₀ t)‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
