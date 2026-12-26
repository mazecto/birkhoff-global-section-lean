import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0`. There is a smooth
nowhere-vanishing `g : ℂ → ℂ` such that, for every `t`, `φ(t)` is a nonzero real multiple of
`g(e^{2πit}) e^{2πikt}`. -/
theorem exists_gauge_of_hasLoopWind (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ ζ, g ζ ≠ 0) ∧
      ∀ t : ℝ, ∃ s : ℝ, s ≠ 0 ∧ φ t = s • (g (ccwLoop 1 t) * ccwLoop 1 t ^ k) := by
  sorry

end FiniteEnergyPlane
