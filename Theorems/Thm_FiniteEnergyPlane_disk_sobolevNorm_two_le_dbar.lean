import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The `W^{2,p}` estimate up to the boundary for the Cauchy–Riemann operator on the unit disk `D` with a
real boundary condition of winding type `k`, `1 < p < ∞`. Let `c ≠ 0` and `k ∈ ℤ`. There is a constant
`C` such that every `w` smooth on the closed unit disk with `w(e^{2πit}) ∈ ℝ c e^{2πikt}` satisfies
`‖w‖_{W^{2,p}(D)} ≤ C (‖∂ₛw + i ∂ₜw‖_{W^{1,p}(D)} + ‖w‖_{L^p(D)})`. -/
theorem disk_sobolevNorm_two_le_dbar (c : ℂ) (hc : c ≠ 0) (k : ℤ) (p : ℝ≥0∞) (hp : 1 < p)
    (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) w ≤
        C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) (fun z => ds w z + Complex.I * dt w z) +
          eLpNorm w p (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
