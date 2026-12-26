import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Boundary tangents of a map whose boundary loop runs on an immersed surface. Let `e : ℂ → F` be `C¹`
with injective derivative at the points `c t`, let `c` be continuous, and let `u` be `C¹` on the closed
unit disk with `u(e^{2πit}) = e(c(t))` for all `t`. Then the derivative of `u` (within the closed disk)
at `e^{2πit}` in the tangent direction `i e^{2πit}` of the circle lies in the tangent plane
`De(c(t)) ℝ²`. -/
theorem fderivWithin_ccwLoop_mem_range_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : ℂ → F) (he : ContDiff ℝ 1 e) (c : ℝ → ℂ)
    (hc : Continuous c) (hinj : ∀ t, Function.Injective (fderiv ℝ e (c t))) (u : ℂ → F)
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) (huc : ∀ t, u (ccwLoop 1 t) = e (c t)) (t : ℝ) :
    fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) ∈
      Set.range (fderiv ℝ e (c t)) := by
  sorry

end FiniteEnergyPlane
