import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Upper semicontinuity of the positive `dλ₀`-area. Let `E p` be a family of maps `ℂ → V 1` with `E p₀` of class `C¹`, such that
`D(E p)(w) → D(E p₀)(z)` as `(p, w) → (p₀, z)` for every `z` in the closed unit disk. If `E p₀` has area less than `C`, then so has
`E p` for all `p` near `p₀`. -/
theorem eventually_diskArea_lt_of_tendsto_fderiv {P : Type*} [TopologicalSpace P] (E : P → ℂ → V 1)
    (p₀ : P) (he : ContDiff ℝ 1 (E p₀))
    (hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun q : P × ℂ => fderiv ℝ (E q.1) q.2)
      (𝓝 (p₀, z)) (𝓝 (fderiv ℝ (E p₀) z)))
    (C : ℝ≥0∞) (hC : diskArea (E p₀) < C) :
    ∀ᶠ p in 𝓝 p₀, diskArea (E p) < C := by
  sorry

end FiniteEnergyPlane
