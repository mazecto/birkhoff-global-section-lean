import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection

open HryniewiczCriterion
open scoped ContDiff

/-- Coordinates in `ξ` of vectors tangent to a disk bounded by a periodic orbit. Let `e` map the point
`circlePoint t` to `x(Tt)` for all `t`, and suppose that the projection to `ξ` of the image of the
outward radial vector at `circlePoint s` is `r (cos θ Z₁ + sin θ Z₂)`. Then the projection of `De(a)` has
`ξ`-coordinates `-⟨a, circlePoint s⟩ r (cos (θ + π), sin (θ + π))`. -/
theorem HryniewiczCriterion.xiCoords_reebProjection_fderiv_circlePoint {H : R4 → ℝ}
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    {e : Plane → R4} (he : ContDiff ℝ ∞ e) (hb : ∀ t, e (circlePoint t) = P.x (P.T * t))
    {r θ : ℝ} {s : ℝ}
    (hN : reebProjection H (P.x (P.T * s)) (fderiv ℝ e (circlePoint s) (circlePoint s)) =
      r • (Real.cos θ • xiFrame1 H (P.x (P.T * s)) + Real.sin θ • xiFrame2 H (P.x (P.T * s))))
    (a : Plane) :
    xiCoords H (P.x (P.T * s)) (reebProjection H (P.x (P.T * s)) (fderiv ℝ e (circlePoint s) a)) =
      (-(a 0 * circlePoint s 0 + a 1 * circlePoint s 1) * r) • rotationVector (θ + Real.pi) := by sorry
