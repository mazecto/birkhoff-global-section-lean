import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `m ∈ ℕ` and let `v` be continuous on the closed unit disk `D` and smooth on the open disk.
If there are `U, H` that are `C^m` on `D` with `Dv(z)(iz) = U(z)` and `∂ₛv(z) + i ∂ₜv(z) = H(z)`
for all `z` in the open disk, then `v` is `C^{m+1}` on `D`. -/
theorem contDiffOn_closedBall_succ_of_fderiv_I_mul (m : ℕ) (v U H : ℂ → ℂ)
    (hv : ContinuousOn v (closedBall 0 1)) (hv' : ContDiffOn ℝ ∞ v (ball 0 1))
    (hU : ContDiffOn ℝ m U (closedBall 0 1)) (hH : ContDiffOn ℝ m H (closedBall 0 1))
    (hUv : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ v z (Complex.I * z) = U z)
    (hHv : ∀ z ∈ ball (0 : ℂ) 1, ds v z + Complex.I * dt v z = H z) :
    ContDiffOn ℝ (m + 1 : ℕ) v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
