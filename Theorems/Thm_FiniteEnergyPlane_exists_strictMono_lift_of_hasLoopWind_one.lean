import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- An injective loop of winding number one on the unit circle has a strictly increasing lift. Let `γ` be a
`1`-periodic loop in `ℂ` with `‖γ t‖ = 1`, winding number `1`, and injective on `[0, 1)`. Then
`γ(t) = e^{2πiθ(t)}` for a continuous strictly increasing `θ : ℝ → ℝ` with `θ(t + 1) = θ(t) + 1`. -/
theorem exists_strictMono_lift_of_hasLoopWind_one (γ : ℝ → ℂ) (hγ : HasLoopWind γ 1)
    (h1 : ∀ t, ‖γ t‖ = 1) (hinj : InjOn γ (Ico 0 1)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
      ∀ t, γ t = ccwLoop 1 (θ t) := by
  sorry

end FiniteEnergyPlane
