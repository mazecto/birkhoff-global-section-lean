import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Action of a loop transverse to the characteristic foliation of a disk. Let `e : ℂ → V 1` be
smooth, and suppose its characteristic field vanishes at a point `z₀` of the open unit disk, every
characteristic leaf of the closed unit disk issues from `z₀` and reaches the unit circle, and
`e*λ₀` is positive on the counterclockwise tangent vector `i z` at every point `z` of the unit circle.
Let `c` be a `C¹` loop in the closed unit disk that winds once around `z₀` and is transverse to the
characteristic field, i.e. `e*λ₀(c'(t)) ≠ 0` for all `t`. Then the integral `∫₀¹ e*λ₀(c'(t)) dt` is at
most the positive part of the `dλ₀`-area of `e`. -/
theorem ofReal_integral_liouville_le_diskArea (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (hcA : ∀ t, c t ∈ closedBall (0 : ℂ) 1)
    (hw : HasLoopWind (fun t => c t - z₀) 1)
    (htr : ∀ t, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..1, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t))) ≤
      diskArea e := by
  sorry

end FiniteEnergyPlane
