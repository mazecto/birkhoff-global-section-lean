import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` be smooth, nonvanishing and `J̃`-holomorphic on an open set `U` containing
`{z : R < ‖z‖}`, and suppose that `π ∂ₛu` (in the global frame, `piDs H u`) has winding number `k`
along every counterclockwise circle `t ↦ ρ e^{2πit}` with `ρ > R`. Then the asymptotic winding of
`u` at the positive puncture `∞` in the cylindrical coordinates `cylInf` is `k + 1`. -/
theorem hasWindInfAt_cylInf_of_hasLoopWind (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u U) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) (R : ℝ)
    (hRU : ∀ z : ℂ, R < ‖z‖ → z ∈ U) (k : ℤ)
    (hk : ∀ ρ > R, HasLoopWind (fun t => piDs H u (ccwLoop ρ t)) k) :
    HasWindInfAt H u cylInf 1 (k + 1) := by
  sorry

end FiniteEnergyPlane
