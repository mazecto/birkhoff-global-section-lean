import Theorems.Thm_HryniewiczCriterion_exists_homogeneous_convex_model
import Theorems.Thm_HryniewiczCriterion_homogeneous_windingInterval_gt_one
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_isSymplecticPath
import Theorems.Thm_HryniewiczCriterion_windingInterval_narrow
import Theorems.Thm_HryniewiczCriterion_czIndexOfPath_ge_three_iff
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

section


open HryniewiczCriterion
open scoped ContDiff

private theorem solution
    (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (hpos : ∀ x : R4, H x = 1 → ∀ v : R4, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ H) x v v)
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4))
    (hY : IsLinearizedFlow H P.x Y) :
    3 ≤ czIndexOfPath (linearizedXiPath H P Y) := by
  obtain ⟨K, hK, -, hA⟩ := exists_homogeneous_convex_model H hS hpos
  obtain ⟨Q, Z, hZ, hWI⟩ := hA P Y hY
  have hgt := homogeneous_windingInterval_gt_one K hK Q Z hZ
  rw [hWI] at hgt
  obtain ⟨hs, hdet, h0⟩ := linearizedXiPath_isSymplecticPath H hS P Y hY
  obtain ⟨a, b, hab, hw, hwid⟩ := windingInterval_narrow _ hs hdet h0
  exact (czIndexOfPath_ge_three_iff _ a b hab hw (by linarith)).2 hgt

end

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.ambient_positive_czIndex_ge_three
    (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (hpos : ∀ x : R4, H x = 1 → ∀ v : R4, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ H) x v v)
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4))
    (hY : IsLinearizedFlow H P.x Y) :
    3 ≤ czIndexOfPath (linearizedXiPath H P Y) := by
  first
  | exact _root_.solution H hS hpos P Y hY
  | (apply _root_.solution <;> assumption)
