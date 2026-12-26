import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 42 (the part on zeros and connections of saddles). Let `e` embed the disk of radius `ρ` into
`S`, let `1 < r < ρ`, and let `U` be open with closure in the disk of radius `r` and no zero of the
characteristic field on its frontier. Arbitrarily `C^k`-close to `e` there is a disk `e'`, embedded on the disk
of radius `r` and equal to `e` near every point off `U`, whose zeros in `U` are nondegenerate, such that no nonconstant leaf in
`U` joins two hyperbolic zeros in `U` (equal or not). -/
theorem exists_disk_nondegenerate_no_connection (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (U : Set ℂ) (hU : IsOpen U) (hUr : closure U ⊆ ball 0 r)
    (hfr : ∀ z ∈ frontier U, charField e z ≠ 0) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      (∀ z ∈ U, charField e' z = 0 → charDet e' z ≠ 0) ∧
      ∀ σ : ℝ → ℂ, IsCharCurve e' σ → Set.range σ ⊆ U → charField e' (σ 0) ≠ 0 →
        ∀ z₁ ∈ U, ∀ z₂ ∈ U, charField e' z₁ = 0 → charDet e' z₁ < 0 →
          charField e' z₂ = 0 → charDet e' z₂ < 0 →
          ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) := by
  sorry

end FiniteEnergyPlane
