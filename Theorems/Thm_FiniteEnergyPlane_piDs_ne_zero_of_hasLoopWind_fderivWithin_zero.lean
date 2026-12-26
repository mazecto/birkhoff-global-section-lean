import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `u` be a `J̃`-holomorphic disk without punctures, smooth on the closed unit disk and avoiding `0` there,
and let `w = proj ∘ u`. If the loop `t ↦ π ∂ₛw(e^{2πit})` on the unit circle (derivative within the closed disk,
coordinates in the global frame of `ξ`) is nowhere zero with winding number `0`, then `π ∂ₛw` vanishes nowhere in
the open unit disk. -/
theorem piDs_ne_zero_of_hasLoopWind_fderivWithin_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hw : HasLoopWind (fun t => xiCoordC H (proj H (u (ccwLoop 1 t)))
      (piXi H (proj H (u (ccwLoop 1 t)))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) (ccwLoop 1 t) 1))) 0) :
    ∀ z ∈ ball (0 : ℂ) 1, piDs H u z ≠ 0 := by
  sorry

end FiniteEnergyPlane
