import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `e` embed the disk of radius `r` into the round sphere, and let a closed leaf bound `Ω ∋ z₀`, as in `IsClosedLeafDisk`. For every compact `K ⊆ Ω` there is a
reparametrization `ψ` such that `e ∘ ψ` embeds a round disk of radius `R`, has a positive nicely elliptic zero as its only zero there, and embedded holomorphic disks with
boundary loop in `e(K)` have it in `(e ∘ ψ)({|z| < s})`, `s < R`, while those with loop in the latter set have it in `e(Ω)`. -/
theorem exists_reparam_of_isClosedLeafDisk (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (K : Set ℂ) (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ (ψ : ℂ → ℂ) (w₀ : ℂ) (R s : ℝ), s < R ∧ IsEmbeddedDisk roundH (e ∘ ψ) R ∧
      HasNicelyEllipticPoint (e ∘ ψ) w₀ R ∧
      (∀ u, IsEmbeddedHoloDisk roundH roundJ e z₀ K u →
        IsEmbeddedHoloDisk roundH roundJ (e ∘ ψ) w₀ (ball 0 s) u) ∧
      ∀ u, IsEmbeddedHoloDisk roundH roundJ (e ∘ ψ) w₀ (ball 0 s) u →
        IsEmbeddedHoloDisk roundH roundJ e z₀ Ω u := by
  sorry

end FiniteEnergyPlane
