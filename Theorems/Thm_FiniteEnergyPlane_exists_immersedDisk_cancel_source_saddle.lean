import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Cancelling two zeros of the characteristic field of an immersed disk. Let `e` immerse the disk of radius `ρ` into a strictly star-shaped level, `1 < r < ρ`, `e` map the closed
ball of radius `r` into the open set `O`, and `U` an open subset of the ball of radius `r` in which `z₁`, with positive determinant, and `z₂`, with negative determinant, are
the only zeros. Suppose the traces at both zeros are positive and an integral curve in `U` runs from `z₁` to `z₂`, or both are negative and it runs from `z₂` to `z₁`. Then
there is an immersed disk of a radius `r' > r`, equal to `e` off `U`, still mapping into `O`, and injective if `e` is, whose characteristic field has no zeros in `U`. -/
theorem exists_immersedDisk_cancel_source_saddle (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e (closedBall 0 r) O) (U : Set ℂ) (hU : IsOpen U) (hUr : U ⊆ ball 0 r)
    (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (h₁ : charField e z₁ = 0) (h₁d : 0 < charDet e z₁) (h₂ : charField e z₂ = 0) (h₂d : charDet e z₂ < 0)
    (honly : ∀ z ∈ U, charField e z = 0 → z = z₁ ∨ z = z₂) (σ : ℝ → ℂ) (hσ : IsCharCurve e σ) (hσU : range σ ⊆ U)
    (hs : (0 < charTrace e z₁ ∧ 0 < charTrace e z₂ ∧ Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
      (charTrace e z₁ < 0 ∧ charTrace e z₂ < 0 ∧ Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :
    ∃ (e' : ℂ → V 1) (r' : ℝ), r < r' ∧ IsImmersedDisk H e' r' ∧ (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r')) ∧ MapsTo e' (closedBall 0 r) O ∧
      (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧ ∀ z ∈ U, charField e' z ≠ 0 := by
  sorry

end FiniteEnergyPlane
