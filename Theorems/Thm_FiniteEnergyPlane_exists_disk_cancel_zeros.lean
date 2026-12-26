import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Proposition 43 (Giroux's elimination lemma). Let `e` embed the disk of radius `ρ` into `S`, and let
`1 < r < ρ`. Let `z₁` be a nicely elliptic and `z₂` a hyperbolic zero of the same sign, joined by a leaf, and let `U` be
open, with closure in the disk of radius `r`, containing the leaf, `z₁` and `z₂`. There is a disk `e'`,
embedded on the disk of radius `r` and equal to `e` near every point off `U`, whose zeros in `U` are those of `e` other than `z₁` and
`z₂`. -/
theorem exists_disk_cancel_zeros (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (U : Set ℂ) (hU : IsOpen U) (hUr : closure U ⊆ ball 0 r) (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U)
    (h₁ : IsNicelyEllipticZero e z₁) (h₂ : charField e z₂ = 0) (h₂' : charDet e z₂ < 0)
    (hsign : 0 < charTrace e z₁ * charTrace e z₂) (σ : ℝ → ℂ) (hσ : IsCharCurve e σ)
    (hσU : Set.range σ ⊆ U)
    (hσ' : (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
      (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :
    ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧
      ∀ z ∈ U, charField e' z = 0 ↔ charField e z = 0 ∧ z ≠ z₁ ∧ z ≠ z₂ := by
  sorry

end FiniteEnergyPlane
