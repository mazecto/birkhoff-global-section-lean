import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Thickening an immersed disk. Let `e` immerse the disk of radius `ρ` into the strictly star-shaped level `S`, and let `R < ρ`. There are an open set
`U ⊆ ℂ × ℝ` containing the closed disk of radius `R` in the slice `s = 0` and a map `P`, smooth on `U`, with values in `S`, with `P (z, 0) = e z`, and with
injective differentials on `U`. If `e` is injective on the open disk of radius `ρ`, then `P` is injective on `U`. -/
theorem exists_thickening_of_isImmersedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ R : ℝ)
    (he : IsImmersedDisk H e ρ) (hRρ : R < ρ) :
    ∃ (P : ℂ × ℝ → V 1) (U : Set (ℂ × ℝ)), IsOpen U ∧ (∀ z ∈ closedBall (0 : ℂ) R, (z, (0 : ℝ)) ∈ U) ∧
      ContDiffOn ℝ ∞ P U ∧ (∀ p ∈ U, H (P p) = 1) ∧ (∀ z ∈ ball (0 : ℂ) ρ, P (z, 0) = e z) ∧
      (∀ p ∈ U, Function.Injective (fderiv ℝ P p)) ∧ (InjOn e (ball 0 ρ) → InjOn P U) := by
  sorry

end FiniteEnergyPlane
