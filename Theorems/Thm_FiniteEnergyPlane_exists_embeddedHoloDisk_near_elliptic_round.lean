import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 36, for the round sphere with the standard complex structure. Let `e` embed the disk of
radius `ρ` into the round sphere, let `1 < r < ρ`, and let `z₀` be a positive elliptic zero of its characteristic field in
the disk of radius `r`. Let `ε > 0`. In every neighbourhood of `z₀` there is a neighbourhood `W` of `z₀` and a disk `e'`, `ε`-close to `e`,
embedded on the disk of radius `r` and equal to `e` near every point off `W` and at `z₀`, for which `z₀` is a positive nicely
elliptic zero, the only zero in `W`, from which all leaves through `W` issue, such that there is an embedded
holomorphic disk with boundary loop in `e'(W)`, winding once around `e'(z₀)`. -/
theorem exists_embeddedHoloDisk_near_elliptic_round (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk roundH e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) r) (h₀ : charField e z₀ = 0) (hdet : 0 < charDet e z₀)
    (htr : 0 < charTrace e z₀) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ W ∈ 𝓝 z₀, W ⊆ U ∧ ∃ e' : ℂ → V 1, IsEmbeddedDisk roundH e' r ∧ (∀ z ∉ W, e' =ᶠ[𝓝 z] e) ∧
      e' z₀ = e z₀ ∧ (∀ z, ‖e' z - e z‖ ≤ ε) ∧ (∀ z ∈ W, charField e' z = 0 ↔ z = z₀) ∧ IsNicelyEllipticZero e' z₀ ∧
      0 < charTrace e' z₀ ∧ LeavesIssueFrom e' z₀ W ∧
      ∃ u : ℂ → V 1, IsEmbeddedHoloDisk roundH roundJ e' z₀ W u := by
  sorry

end FiniteEnergyPlane
