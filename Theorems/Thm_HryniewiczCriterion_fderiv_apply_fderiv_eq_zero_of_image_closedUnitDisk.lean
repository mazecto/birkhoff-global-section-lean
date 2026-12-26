import Definitions.Def_HryniewiczCriterion_GlobalSection

open HryniewiczCriterion
open scoped ContDiff

/-- If a smooth map `e` sends the closed unit disk into the level `S = H⁻¹(1)`, then at every boundary
point of the disk the range of `De` lies in `ker dH`. -/
theorem HryniewiczCriterion.fderiv_apply_fderiv_eq_zero_of_image_closedUnitDisk {H : R4 → ℝ}
    (hH : ContDiff ℝ ∞ H) {e : Plane → R4} (he : ContDiff ℝ ∞ e)
    (heS : e '' closedUnitDisk ⊆ energySurface H) (s : ℝ) (a : Plane) :
    fderiv ℝ H (e (circlePoint s)) (fderiv ℝ e (circlePoint s) a) = 0 := by sorry
