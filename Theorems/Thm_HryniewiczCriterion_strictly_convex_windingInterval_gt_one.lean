import Theorems.Thm_HryniewiczCriterion_exists_ambient_positive_contact_model
import Theorems.Thm_HryniewiczCriterion_ambient_positive_czIndex_ge_three
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_isSymplecticPath
import Theorems.Thm_HryniewiczCriterion_windingInterval_narrow
import Theorems.Thm_HryniewiczCriterion_czIndexOfPath_ge_three_iff
import Mathlib.Tactic.Linarith
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

section


open HryniewiczCriterion
open scoped ContDiff
set_option autoImplicit false

private theorem solution (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (hC : IsStrictlyConvexLevel H)
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y) :
    ∀ d ∈ windingInterval (linearizedXiPath H P Y), 1 < d := by
  obtain ⟨G, hG, _hsurface, hpos, htransfer⟩ := exists_ambient_positive_contact_model H hS hC
  obtain ⟨Q, Z, hZ, heq⟩ := htransfer P Y hY
  have hindex := ambient_positive_czIndex_ge_three G hG hpos Q Z hZ
  obtain ⟨hsmooth, hdet, hzero⟩ := linearizedXiPath_isSymplecticPath G hG Q Z hZ
  obtain ⟨a, b, hab, hw, hwidth⟩ :=
    windingInterval_narrow (linearizedXiPath G Q Z) hsmooth hdet hzero
  have hbound := (czIndexOfPath_ge_three_iff (linearizedXiPath G Q Z) a b hab hw
    (by linarith : b - a < 1)).mp hindex
  simpa only [heq] using hbound

end

namespace HryniewiczCriterion

/-- Hofer–Wysocki–Zehnder, Ann. of Math. 148 (1998), Theorem 3.4, in winding form
(Hryniewicz, arXiv:1105.2077, pp. 2 and 5–6): on a strictly convex, strictly star-shaped
level in `ℝ⁴`, every vector of `ξ` turns strictly more than once under the linearized
flow along any periodic orbit, i.e. the winding interval lies in `(1, ∞)`. -/
theorem strictly_convex_windingInterval_gt_one (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (hC : IsStrictlyConvexLevel H)
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y) :
    ∀ d ∈ windingInterval (linearizedXiPath H P Y), 1 < d := by
  first
  | exact _root_.solution H hS hC P Y hY
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
