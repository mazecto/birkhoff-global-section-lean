import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` be smooth, nonvanishing and `J̃`-holomorphic on an open set `U` containing the circle
of radius `e^{2π s}`. If `π ∂ₛu` (in the global frame, `piDs H u`) has winding number `k` along
that circle, then the loop `t ↦ π ∂ₛw(s, t)` in the cylindrical coordinates `cylInf` has winding
number `k + 1`. -/
theorem hasLoopWind_cylInf_of_hasLoopWind_circle (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u U) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) (s : ℝ)
    (hmem : ∀ t, ccwLoop (Real.exp (2 * π * s)) t ∈ U) (k : ℤ)
    (hk : HasLoopWind (fun t => piDs H u (ccwLoop (Real.exp (2 * π * s)) t)) k) :
    HasLoopWind (fun t => xiCoordC H (endW H u cylInf (s, t))
      (piXi H (endW H u cylInf (s, t)) (fderiv ℝ (endW H u cylInf) (s, t) (1, 0)))) (k + 1) := by
  sorry

end FiniteEnergyPlane
