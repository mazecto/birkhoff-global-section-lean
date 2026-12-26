import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `e` be an embedded disk in `S` whose characteristic field has the nicely elliptic point `z₀` as its only
zero, and let `u` be a `J̃`-holomorphic disk without punctures whose boundary loop is `t ↦ e(c(t))`, with `c` in the
open unit disk winding once around `z₀`. If the Reeb field is not tangent to `e` at the points `c(t)`, then the loop
`t ↦ π ∂ₛw(e^{2πit})`, `w = proj ∘ u` (derivative within the closed disk, coordinates in the global frame of `ξ`), is
nowhere zero and has winding number `0`. -/
theorem hasLoopWind_fderivWithin_zero_of_isDiskCurve (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (u : ℂ → V 1) (hu : IsDiskCurve H J e z₀ (ball 0 1) ∅ u)
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ (ball 0 1) u c)
    (hR : ∀ t, reeb H (e (c t)) ∉ Set.range (fderiv ℝ e (c t))) :
    HasLoopWind (fun t => xiCoordC H (proj H (u (ccwLoop 1 t)))
      (piXi H (proj H (u (ccwLoop 1 t)))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) (ccwLoop 1 t) 1))) 0 := by
  sorry

end FiniteEnergyPlane
