import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `v` and `u` continuous on the closed unit disk `D`, and `α_j ≠ 0` with `α_j → 0`. If
`(e^{-ikα_j} v(e^{iα_j} ·) - v) / α_j → u` uniformly on `D`, then for every `z ∈ D` the function
`α ↦ e^{-ikα} v(e^{iα} z)` has derivative `u(z)` at `α = 0`. -/
theorem hasDerivAt_rotate_of_tendstoUniformlyOn (k : ℤ) (v u : ℂ → ℂ)
    (hv : ContinuousOn v (closedBall 0 1)) (hu : ContinuousOn u (closedBall 0 1))
    (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0) (hα : Tendsto α atTop (𝓝 0))
    (hq : TendstoUniformlyOn (fun j z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        v (Complex.exp ((α j : ℂ) * Complex.I) * z) - v z) / (α j : ℂ)) u atTop (closedBall 0 1)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt
      (fun a : ℝ => Complex.exp (-((k : ℂ) * a) * Complex.I) * v (Complex.exp ((a : ℂ) * Complex.I) * z))
      (u z) 0 := by
  sorry

end FiniteEnergyPlane
