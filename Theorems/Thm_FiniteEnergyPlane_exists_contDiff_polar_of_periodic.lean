import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A smooth `1`-periodic loop `w` in `ℂ \ {0}` has a smooth angle: `w = |w| e^{iθ}` with `θ` smooth and
`θ(s + 1) = θ(s) + 2πk`, where the integer `k` is the winding number of `w`. -/
theorem exists_contDiff_polar_of_periodic (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (hper : ∀ s, w (s + 1) = w s) (h0 : ∀ s, w s ≠ 0) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ s, θ (s + 1) = θ s + 2 * π * k) ∧
      (∀ s, w s = (‖w s‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) ∧ HasLoopWind w k := by
  sorry

end FiniteEnergyPlane
